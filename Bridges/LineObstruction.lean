module

public import Bridges.LineLift

/-!
# Failure of lifting and nontriviality at a specified order

The order of the first failure is defined using global sections of
the ANNS module, before passing to coordinates. Uniform failure for
all reduced generators rules out any trivialization on Y_k.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff ENNReal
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

open Classical in
/-- The first unsuccessful order for a fixed section, or infinity. -/
def firstFailure {F : Frames A ι} {hF : Y ⊆ ⋃ i, (F.U i : Set X)}
    (z : H0 (F.onPower hy hF 0)) : ℝ≥0∞ :=
  if h : ∃ k, ¬ Lifts z k then Nat.find h else ⊤

theorem firstFailure_eq {z : H0 (onY h hy L hc 0)} (hz : Generates z) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (τ : Flat.CenterGenerator Y L), (∀ i, τ.coeff i = jet h z i) →
      firstFailure z = obstructionOrder τ := by
  let := h.charted
  let := h.complex ∞
  intro τ he
  classical
  unfold firstFailure obstructionOrder
  have eq : (fun k => ¬ Lifts z k) = (fun k => IsEmpty (Extension τ k)) :=
    funext fun k => propext ((not_congr (lifts_iff hz k τ he)).trans not_nonempty_iff)
  simp only [show ∀ k, (¬ Lifts z k) = IsEmpty (Extension τ k) from congrFun eq]

theorem firstFailure_top {z : H0 (onY h hy L hc 0)} (hz : Generates z) :
    firstFailure z = ⊤ ↔ InfiniteType z := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨τ,he⟩ := center_exists z hz
  rw [firstFailure_eq hz τ he,obstructionOrder_eq_top,infinite_iff hz τ he]

theorem firstFailure_pos {z : H0 (onY h hy L hc 0)} (hz : Generates z) :
    0 < firstFailure z := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨τ,he⟩ := center_exists z hz
  rw [firstFailure_eq hz τ he]
  exact order_positive τ

theorem lifts_below {z : H0 (onY h hy L hc 0)} (hz : Generates z) (k : ℕ) :
    Lifts z k ↔ (k : ℝ≥0∞) < firstFailure z := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨τ,he⟩ := center_exists z hz
  rw [firstFailure_eq hz τ he,lifts_iff hz k τ he,extension_iff_lt]

theorem trivial_iff_extension (h : A.Pure n) (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, W i) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ L : Flat.LineCocycle (E := H n) W,
      Nonempty (Structure _ ≅ onY h hy L hc k) ↔
        ∃ τ : Flat.CenterGenerator Y L, Nonempty (Extension τ k) := by
  let := h.charted
  let := h.complex ∞
  intro L
  rw [trivial_iff]
  constructor
  · rintro ⟨s,hs⟩
    let z := down (Nat.zero_le k) s
    have hz : Generates z := down_generates _ hs
    obtain ⟨τ,he⟩ := center_exists z hz
    exact ⟨τ,(lifts_iff hz k τ he).mp ⟨s,rfl⟩⟩
  rintro ⟨τ,he⟩
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := center_section h hy hc L τ
  obtain ⟨s,hs,_⟩ := (generating_lift h hz k).mp ((lifts_iff hz k τ hz').mpr he)
  exact ⟨s,hs⟩

theorem no_generator (h : A.Pure n) (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, W i) (k : ℕ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ L : Flat.LineCocycle (E := H n) W,
      (∀ τ : Flat.CenterGenerator Y L, IsEmpty (Extension τ k)) →
      (∀ s : H0 (onY h hy L hc k), ¬ Generates s) ∧
      IsEmpty (Structure _ ≅ onY h hy L hc k) ∧
      ∀ z : H0 (onY h hy L hc 0), Generates z →
        ¬ Lifts z k ∧ ¬ InfiniteType z ∧ 0 < firstFailure z ∧ firstFailure z ≤ (k : ℝ≥0∞) := by
  let := h.charted
  let := h.complex ∞
  intro L hf
  have hne : ¬ Nonempty (Structure _ ≅ onY h hy L hc k) := by
    rw [trivial_iff_extension h hy hc k L]
    exact fun ⟨τ,ht⟩ => ht.elim (hf τ).false
  refine ⟨fun s hs => hne (trivial_iff.mpr ⟨s,hs⟩),not_nonempty_iff.mp hne,?_⟩
  intro z hz
  obtain ⟨τ,he⟩ := center_exists z hz
  have hn : ¬ Lifts z k := fun e => ((lifts_iff hz k τ he).mp e).elim (hf τ).false
  exact ⟨hn,fun hi => hn (hi k),firstFailure_pos hz,le_of_not_gt (mt (lifts_below hz k).mpr hn)⟩

end Line
end DivisorNeighborhoods.Lecture
