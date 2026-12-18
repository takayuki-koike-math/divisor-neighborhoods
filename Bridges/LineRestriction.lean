module

public import Bridges.LineCoordinates
public import Bridges.LectureTruncation

/-!
# Restricting a system of holomorphic frames to a closed subspace

The ambient charts need only cover the support. The cocycle and its
inverse descend in the full quotient rings on the nonreduced space.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace Line
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} {ι : Type} {W : ι → Set X}

/-- Transitions as actual sections on ambient overlaps. -/
structure Frames (A : ComplexGeometry.Atlas X) (ι : Type) where
  U : ι → Opens X
  g : ∀ i j, A.Ring (U i ⊓ U j)
  id : ∀ i (x : X) (hi : x ∈ U i), (g i i).val ⟨x,hi,hi⟩ = 1
  law : ∀ i j k (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    (g i j).val ⟨x,hi,hj⟩ * (g j k).val ⟨x,hj,hk⟩ = (g i k).val ⟨x,hi,hk⟩

def ofLine (h : A.Pure n) : letI := h.charted
    Flat.LineCocycle (E := H n) W → Frames A ι := by
  let := h.charted
  intro L
  let V := fun i => (⟨W i,L.isOpen i⟩ : Opens X)
  refine ⟨V,fun i j => Neighborhood.ambient h (U := V i ⊓ V j) (L.g i j) (L.hol i j),?_,?_⟩
  · intro i x hi
    have he := L.law i i i x ⟨⟨hi,hi⟩,hi⟩
    exact mul_left_cancel₀ (L.ne i i x ⟨hi,hi⟩) (he.trans (mul_one _).symm)
  exact fun i j k x hi hj hk => L.law i j k x ⟨⟨hi,hj⟩,hk⟩

namespace Frames
variable (F : Frames A ι) (J : DefiningIdeal A.object)

def transition (i j : ι) (x : J.base) (hi : x.val ∈ F.U i) (hj : x.val ∈ F.U j) : J.Q x :=
  J.proj (R := A.object) (U := F.U i ⊓ F.U j) x ⟨hi,hj⟩ (F.g i j)

theorem transition_self (i : ι) (x : J.base) (hi : x.val ∈ F.U i) :
    F.transition J i i x hi hi = 1 := by
  have he : F.g i i = 1 := Subtype.ext (funext fun p => F.id i p.val p.property.1)
  rw [transition,he,map_one]

theorem transition_mul (i j l : ι) (x : J.base) (hi : x.val ∈ F.U i) (hj : x.val ∈ F.U j)
    (hl : x.val ∈ F.U l) :
    F.transition J i j x hi hj * F.transition J j l x hj hl = F.transition J i l x hi hl := by
  let T := F.U i ⊓ F.U j ⊓ F.U l
  let a : T ≤ F.U i ⊓ F.U j := inf_le_left
  let b : T ≤ F.U j ⊓ F.U l := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  let c : T ≤ F.U i ⊓ F.U l := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have ht : x.val ∈ T := ⟨⟨hi,hj⟩,hl⟩
  have eq : cut (R := A.object) a (F.g i j) * cut (R := A.object) b (F.g j l) =
      cut (R := A.object) c (F.g i l) := by
    apply Subtype.ext
    funext p
    change (show A.Ring T from cut (R := A.object) a (F.g i j)).val p *
      (show A.Ring T from cut (R := A.object) b (F.g j l)).val p =
      (show A.Ring T from cut (R := A.object) c (F.g i l)).val p
    rw [LocalToJet.cut_apply,LocalToJet.cut_apply,LocalToJet.cut_apply]
    exact F.law i j l p.val p.property.1.1 p.property.1.2 p.property.2
  have he := congrArg (J.proj (R := A.object) (U := T) x ht) eq
  rw [map_mul] at he
  unfold transition
  exact (congrArg₂ (· * ·) (J.proj_res (R := A.object) (homOfLE a) x ht (F.g i j)).symm
    (J.proj_res (R := A.object) (homOfLE b) x ht (F.g j l)).symm).trans
      (he.trans (J.proj_res (R := A.object) (homOfLE c) x ht (F.g i l)))

def overlap (i j : ι) {T : Opens J.base} (hi : T ≤ J.pre (F.U i)) (hj : T ≤ J.pre (F.U j)) :
    J.ring T :=
  J.restrict (homOfLE (show T ≤ J.pre (F.U i ⊓ F.U j) from fun _ hx => ⟨hi hx,hj hx⟩))
    (J.restriction (F.U i ⊓ F.U j) (F.g i j))

theorem overlap_apply (i j : ι) {T : Opens J.base}
    (hi : T ≤ J.pre (F.U i)) (hj : T ≤ J.pre (F.U j)) (x : T) :
    (F.overlap J i j hi hj).val x = F.transition J i j x.val (hi x.property) (hj x.property) := rfl

theorem overlap_mul (i j l : ι) {T : Opens J.base}
    (hi : T ≤ J.pre (F.U i)) (hj : T ≤ J.pre (F.U j)) (hl : T ≤ J.pre (F.U l)) :
    F.overlap J i j hi hj * F.overlap J j l hj hl = F.overlap J i l hi hl :=
  Subtype.ext (funext fun p => F.transition_mul J i j l p.val (hi p.property)
    (hj p.property) (hl p.property))

theorem overlap_inv (i j : ι) {T : Opens J.base}
    (hi : T ≤ J.pre (F.U i)) (hj : T ≤ J.pre (F.U j)) :
    F.overlap J i j hi hj * F.overlap J j i hj hi = 1 :=
  (F.overlap_mul J i j i hi hj hi).trans
    (Subtype.ext (funext fun p => F.transition_self J i p.val (hi p.property)))

def overlapUnit (i j : ι) {T : Opens J.base} (hi : T ≤ J.pre (F.U i)) (hj : T ≤ J.pre (F.U j)) :
    (J.ring T)ˣ := ⟨F.overlap J i j hi hj,F.overlap J j i hj hi,
      F.overlap_inv J i j hi hj,F.overlap_inv J j i hj hi⟩

abbrev space {B : LocRingSpC} (I : DefiningIdeal B) := I.object.space.toRingedSpace

def system (hc : ∀ x ∈ J.support, ∃ i, x ∈ F.U i) : System (space J) where
  I := ι
  U i := J.pre (F.U i)
  cover := top_unique fun x _ => Opens.mem_iSup.mpr (hc x.val x.property)
  unit i j _ hi hj := F.overlapUnit J i j hi hj
  res _ _ _ _ _ _ _ := rfl
  law i j l _ hi hj hl := Units.ext (F.overlap_mul J i j l hi hj hl)

variable {F J}

/-- The coordinate compatibility condition on arbitrary subopens can be
checked in the local quotient rings at individual points of the overlap. -/
theorem compatible_iff (hc : ∀ x ∈ J.support, ∃ i, x ∈ F.U i)
    (v : ∀ i, J.ring (J.pre (F.U i))) :
    (F.system J hc).Compatible v ↔
      ∀ i j (p : J.base) (hi : p.val ∈ F.U i) (hj : p.val ∈ F.U j),
        (v i).val ⟨p,hi⟩ = F.transition J i j p hi hj * (v j).val ⟨p,hj⟩ := by
  constructor
  · intro he i j p hi hj
    let T := J.pre (F.U i) ⊓ J.pre (F.U j)
    have eq := he i j (T := T) inf_le_left inf_le_right
    exact congrArg (fun s : J.ring T => s.val ⟨p,hi,hj⟩) eq
  intro he i j T hi hj
  exact Subtype.ext (funext fun p => he i j p.val (hi p.property) (hj p.property))

end Frames
end Line
end DivisorNeighborhoods.Lecture
