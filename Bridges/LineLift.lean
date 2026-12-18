module

public import Bridges.LineNeighborhood
public import Bridges.JetUnit

/-!
# A generator on the reduced subspace and its lifts

An ambient comparison cocycle defines invertible sheaves on all the
infinitesimal neighborhoods. A section generates if and only if its
restriction generates. We identify the restriction with Ueda's actual
order-zero coefficients, retaining the specified center section.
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



open _root_.DivisorNeighborhoods.Lecture.Line.Frames Assembly Flat.CenterGenerator
variable {Y : Set X} {j k : ℕ} {h : A.Pure n}
    {hy : AnalyticSubset A.object Y} {hc : Y ⊆ ⋃ i, W i}
    {L : letI := h.charted
      Flat.LineCocycle (E := H n) W}

/-- The actual sheaf on Y_k descended from the given ambient line cocycle. -/
abbrev onY (h : A.Pure n) (hy : AnalyticSubset A.object Y)
    (L : letI := h.charted
      Flat.LineCocycle (E := H n) W)
    (hc : Y ⊆ ⋃ i, W i) (k : ℕ) :=
  (ofLine h L).onPower hy hc k

theorem down_iff {F : Frames A ι} {hF : Y ⊆ ⋃ i, (F.U i : Set X)}
    (h : A.Pure n) (a : j ≤ k) (s : H0 (F.onPower hy hF k)) :
    Generates (down a s) ↔ Generates s := by
  let := h.charted
  let := h.complex ∞
  rw [jet_unit h,jet_unit h]
  apply forall_congr'
  intro i
  rw [jet_down]
  exact UnitJet.truncate_unit _ a

theorem transition_germ (h : A.Pure n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (Y : Set X) (L : Flat.LineCocycle (E := H n) W)
      (i l : ι) (p : Y) (hi : p ∈ chart Y L i) (hl : p ∈ chart Y L l),
      LocalToJet.scalar h (x := p.val) (U := (ofLine h L).U i ⊓ (ofLine h L).U l)
        ⟨hi,hl⟩ ((ofLine h L).g i l) =
          (transitionUnit Y L i l p hi hl).val := by
  let := h.charted
  let := h.complex ∞
  intro Y L i l p hi hl
  exact Neighborhood.ambient_germ h (L.g i l) p.val
    (U := (ofLine h L).U i ⊓ (ofLine h L).U l) ⟨hi,hl⟩ (L.hol i l)

theorem overlaps (s : H0 (onY h hy L hc k)) :
    letI := h.charted
    letI := h.complex ∞
    ∀ i l (p : Y) (hi : p ∈ chart Y L i) (hl : p ∈ chart Y L l),
      (jet h s i).val ⟨p,hi⟩ = Ideal.Quotient.mk
        (centerStalkIdeal 𝓘(ℂ,H n) Y p.val ^ (k+1)) (transitionUnit Y L i l p hi hl).val *
        (jet h s l).val ⟨p,hl⟩ := by
  let := h.charted
  let := h.complex ∞
  intro i l p hi hl
  refine (jet_matches h s i l p hi hl).trans ?_
  exact congrArg (· * _) (congrArg (Ideal.Quotient.mk _) (transition_germ h Y L i l p hi hl))

theorem center_exists (s : H0 (onY h hy L hc 0)) (hs : Generates s) :
    letI := h.charted
    letI := h.complex ∞
    ∃ τ : Flat.CenterGenerator Y L, ∀ i, τ.coeff i = jet h s i := by
  let := h.charted
  let := h.complex ∞
  exact UnitJet.center_of_zero (L := L) (jet h s) ((jet_unit h s).mp hs) (overlaps s)

def Lifts {F : Frames A ι} {hF : Y ⊆ ⋃ i, (F.U i : Set X)}
    (z : H0 (F.onPower hy hF 0)) (k : ℕ) : Prop :=
  ∃ s : H0 (F.onPower hy hF k), down (Nat.zero_le _) s = z

def InfiniteType {F : Frames A ι} {hF : Y ⊆ ⋃ i, (F.U i : Set X)}
    (z : H0 (F.onPower hy hF 0)) : Prop :=
  ∀ k, Lifts z k

theorem generating_lift {F : Frames A ι} {hF : Y ⊆ ⋃ i, (F.U i : Set X)}
    (h : A.Pure n) {z : H0 (F.onPower hy hF 0)} (hz : Generates z) (k : ℕ) :
    Lifts z k ↔ ∃ s : H0 (F.onPower hy hF k), Generates s ∧ down (Nat.zero_le _) s = z := by
  constructor
  · rintro ⟨s,e⟩
    exact ⟨s,(down_iff h _ s).mp (e.symm ▸ hz),e⟩
  rintro ⟨s,_,e⟩
  exact ⟨s,e⟩

/-- The section with prescribed reduction, as a family in the jet sheaf. -/
def asExtension {z : H0 (onY h hy L hc 0)} (hz : Generates z) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (τ : Flat.CenterGenerator Y L), (∀ i, τ.coeff i = jet h z i) →
      {s : H0 (onY h hy L hc k) // down (Nat.zero_le _) s = z} → Extension τ k := by
  let := h.charted
  let := h.complex ∞
  intro τ he s
  have hs := (down_iff h (Nat.zero_le k) s.val).mp (s.property.symm ▸ hz)
  exact {
    coeff := jet h s.val
    unit := (jet_unit h _).mp hs
    reduces := fun i => (jet_down h (Nat.zero_le k) s.val i).symm.trans
      ((congrArg (fun t : H0 (onY h hy L hc 0) => jet h t i) s.property).trans (he i).symm)
    overlaps := overlaps s.val }

theorem extension_ext :
    letI := h.charted
    letI := h.complex ∞
    ∀ {τ : Flat.CenterGenerator Y L} {a b : Extension τ k}, a.coeff = b.coeff → a = b := by
  let := h.charted
  let := h.complex ∞
  rintro τ ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ he
  cases he
  rfl

theorem extension_bijective {z : H0 (onY h hy L hc 0)} (hz : Generates z) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (τ : Flat.CenterGenerator Y L) (he : ∀ i, τ.coeff i = jet h z i),
      Function.Bijective (asExtension hz k τ he) := by
  let := h.charted
  let := h.complex ∞
  intro τ he
  constructor
  · intro s t hst
    apply Subtype.ext
    exact jet_ext h fun i => congrArg (fun a : Extension τ k => a.coeff i) hst
  intro a
  have hm : Matches h (ofLine h L) Y k a.coeff := by
    intro i l p hi hl
    refine (a.overlaps i l p hi hl).trans ?_
    exact congrArg (· * _) (congrArg (Ideal.Quotient.mk _) (transition_germ h Y L i l p hi hl).symm)
  obtain ⟨s,hs,_⟩ := jet_exists h (ofLine h L) hy hc k a.coeff hm
  have hred : down (Nat.zero_le k) s = z := by
    apply jet_ext h
    intro i
    refine (jet_down h _ s i).trans ?_
    exact (congrArg (Formal.truncate Y (Nat.zero_le k) (chart Y L i)) (congrFun hs i)).trans
      ((a.reduces i).trans (he i))
  exact ⟨⟨s,hred⟩,extension_ext (h := h) (L := L) hs⟩

def extensionEquiv {z : H0 (onY h hy L hc 0)} (hz : Generates z) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (τ : Flat.CenterGenerator Y L), (∀ i, τ.coeff i = jet h z i) →
      {s : H0 (onY h hy L hc k) // down (Nat.zero_le _) s = z} ≃ Extension τ k :=
  fun τ he => Equiv.ofBijective _ (extension_bijective hz k τ he)

theorem lifts_iff {z : H0 (onY h hy L hc 0)} (hz : Generates z) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (τ : Flat.CenterGenerator Y L), (∀ i, τ.coeff i = jet h z i) →
      (Lifts z k ↔ Nonempty (Extension τ k)) := by
  let := h.charted
  let := h.complex ∞
  intro τ he
  exact nonempty_subtype.symm.trans (extensionEquiv hz k τ he).nonempty_congr

theorem infinite_iff {z : H0 (onY h hy L hc 0)} (hz : Generates z) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (τ : Flat.CenterGenerator Y L), (∀ i, τ.coeff i = jet h z i) →
      (InfiniteType z ↔ Assembly.InfiniteType τ) := by
  let := h.charted
  let := h.complex ∞
  intro τ he
  exact forall_congr' fun k => lifts_iff hz k τ he

/-- Conversely, any given reduced center generator is the coordinate
family of a unique global section of the ANNS invertible module. -/
theorem center_section (h : A.Pure n) (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, W i) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (L : Flat.LineCocycle (E := H n) W) (τ : Flat.CenterGenerator Y L),
      ∃! z : H0 (onY h hy L hc 0), Generates z ∧ ∀ i, τ.coeff i = jet h z i := by
  let := h.charted
  let := h.complex ∞
  intro L τ
  let a := Extension.zero τ
  have hm : Matches h (ofLine h L) Y 0 τ.coeff := by
    intro i l p hi hl
    refine (a.overlaps i l p hi hl).trans ?_
    exact congrArg (· * _) (congrArg (Ideal.Quotient.mk _) (transition_germ h Y L i l p hi hl).symm)
  obtain ⟨s,hs,hu⟩ := jet_exists h (ofLine h L) hy hc 0 τ.coeff hm
  refine ⟨s,⟨(jet_unit h s).mpr ?_,fun i => (congrFun hs i).symm⟩,?_⟩
  · intro i
    rw [congrFun hs i]
    exact τ.coeff_isUnit i
  exact fun t ht => hu t (funext fun i => (ht.2 i).symm)

end Line
end DivisorNeighborhoods.Lecture
