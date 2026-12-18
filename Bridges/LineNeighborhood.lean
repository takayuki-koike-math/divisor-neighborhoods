module

public import Bridges.LinePull

/-!
# The restriction of a line bundle to Y_k

The sheaf is the result of descent in ANNS II.3 on the closed space
of III.2. The restriction of a global section to Y_j uses the actual
quotient rings, with the same ambient trivializations.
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


namespace Frames
open Neighborhood
variable {Y : Set X} {j k : ℕ} {F : Frames A ι}
    {hy : AnalyticSubset A.object Y} {hc : Y ⊆ ⋃ i, (F.U i : Set X)}

theorem covers_power (F : Frames A ι) (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, (F.U i : Set X)) (k : ℕ) : F.Covers (ideal A Y k) := by
  intro x hx
  have hu : x ∈ Y := (Neighborhood.support hy k).le hx
  exact mem_iUnion.mp (hc hu)

/-- The invertible sheaf in these frames on the nonreduced space Y_k. -/
abbrev onPower (F : Frames A ι) (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, (F.U i : Set X)) (k : ℕ) :=
  (F.system (ideal A Y k) (F.covers_power hy hc k)).sheaf

theorem onPower_invertible (F : Frames A ι) (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, (F.U i : Set X)) (k : ℕ) :
    Modules.Invertible (F.onPower hy hc k) :=
  (F.system _ (F.covers_power hy hc k)).invertible

def down (a : j ≤ k) (s : H0 (F.onPower hy hc k)) : H0 (F.onPower hy hc j) :=
  pullSection (Neighborhood.le (A := A) (Y := Y) a) (F.covers_power hy hc j) s

theorem down_component (a : j ≤ k) (s : H0 (F.onPower hy hc k)) (i : ι) :
    component (down a s) i = truncate A Y a (F.U i) (component s i) :=
  component_pull (Neighborhood.le a) (F.covers_power hy hc j) s i

theorem down_generates (a : j ≤ k) {s : H0 (F.onPower hy hc k)} (hs : Generates s) :
    Generates (down a s) :=
  pull_generates (Neighborhood.le a) (F.covers_power hy hc j) hs

theorem down_comp {l : ℕ} (b : l ≤ j) (a : j ≤ k) (s : H0 (F.onPower hy hc k)) :
    down b (down a s) = down (b.trans a) s :=
  pull_comp (Neighborhood.le a) (Neighborhood.le b) s

variable (h : A.Pure n)

def jet (s : H0 (F.onPower hy hc k)) (i : ι) :
    letI := h.charted
    letI := h.complex ∞
    Formal.Section (E := H n) Y k (slice Y (F.U i)) :=
  sections h hy k (F.U i) (component s i)

theorem jet_unit (s : H0 (F.onPower hy hc k)) :
    letI := h.charted
    letI := h.complex ∞
    Generates s ↔ ∀ i, IsUnit (jet h s i) := by
  let := h.charted
  let := h.complex ∞
  exact (generates_iff s).trans (forall_congr' fun i =>
    (sections_unit h hy (component s i)).symm)

theorem jet_ext {s t : H0 (F.onPower hy hc k)} (he : ∀ i, jet h s i = jet h t i) : s = t :=
  component_ext fun i => (sections h hy k (F.U i)).injective (he i)

theorem jet_down (a : j ≤ k) (s : H0 (F.onPower hy hc k)) (i : ι) :
    letI := h.charted
    letI := h.complex ∞
    jet h (down a s) i = Formal.truncate Y a _ (jet h s i) := by
  let := h.charted
  let := h.complex ∞
  exact (congrArg (sections h hy j (F.U i)) (down_component a s i)).trans
    (sections_truncate h hy a (component s i))

/-- Overlap equality in the jet rings, before reduction. -/
def Matches (F : Frames A ι) (Y : Set X) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    (∀ i, Formal.Section (E := H n) Y k (slice Y (F.U i))) → Prop :=
  letI := h.charted
  letI := h.complex ∞
  fun u => ∀ i l (p : Y) (hi : p.val ∈ F.U i) (hl : p.val ∈ F.U l),
    (u i).val ⟨p,hi⟩ = Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ,H n) Y p.val ^ (k+1))
      (LocalToJet.scalar h (U := F.U i ⊓ F.U l) (x := p.val) ⟨hi,hl⟩ (F.g i l)) *
        (u l).val ⟨p,hl⟩

theorem matches_iff (hy : AnalyticSubset A.object Y) (hc : Y ⊆ ⋃ i, (F.U i : Set X))
    (v : ∀ i, Neighborhood.Ring A Y k (F.U i)) :
    Matches h F Y k (fun i => sections h hy k (F.U i) (v i)) ↔
      (F.system _ (F.covers_power hy hc k)).Compatible v := by
  let := h.charted
  let := h.complex ∞
  rw [compatible_iff]
  have eq (i l : ι) (p : Y) (hi : p.val ∈ F.U i) (hl : p.val ∈ F.U l) :
      point h hy k p (F.transition (ideal A Y k) i l (pt hy k p) hi hl) =
        Ideal.Quotient.mk _ (LocalToJet.scalar h (x := p.val)
          (U := F.U i ⊓ F.U l) ⟨hi,hl⟩ (F.g i l)) :=
    point_section h hy k p _ (F.g i l)
  constructor
  · intro hm i l p hi hl
    let y := back hy k p
    apply (point h hy k y).injective
    refine (hm i l y hi hl).trans ?_
    rw [map_mul]
    exact congrArg (· * _) (eq i l y hi hl).symm
  intro he i l p hi hl
  refine (congrArg (point h hy k p) (he i l (pt hy k p) hi hl)).trans ?_
  rw [map_mul,eq]
  rfl

theorem jet_matches (s : H0 (F.onPower hy hc k)) : Matches h F Y k (jet h s) :=
  (matches_iff h hy hc (k := k) (fun i => component s i)).mpr
    ((F.system _ (F.covers_power hy hc k)).compatible s)

theorem jet_exists (F : Frames A ι) (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, (F.U i : Set X)) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ u : ∀ i, Formal.Section (E := H n) Y k (slice Y (F.U i)), Matches h F Y k u →
      ∃! s : H0 (F.onPower hy hc k), jet h s = u := by
  let := h.charted
  let := h.complex ∞
  intro u hu
  let v := fun i => (sections h hy k (F.U i)).symm (u i)
  have he : (fun i => sections h hy k (F.U i) (v i)) = u :=
    funext fun i => (sections h hy k (F.U i)).apply_symm_apply _
  let C := F.system _ (F.covers_power hy hc k)
  have hv : C.Compatible v := (matches_iff h hy hc v).mp (he.symm ▸ hu)
  let s := C.assemble v hv
  have hs : jet h (F := F) (hc := hc) (hy := hy) (k := k) s = u := by
    funext i
    exact (congrArg (sections h hy k (F.U i)) (C.coord_assemble v hv i)).trans
      (congrFun he i)
  exact ⟨s,hs,fun t ht => jet_ext h fun i => congrFun (ht.trans hs.symm) i⟩

end Frames
end Line
end DivisorNeighborhoods.Lecture
