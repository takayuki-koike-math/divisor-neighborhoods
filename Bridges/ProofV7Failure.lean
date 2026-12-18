module

public import Bridges.ProofV7Complement

/-!
# The actual generating section in the statement of Theorem 1.3 (1)

Specialize to the chosen generator of the reduced comparison sheaf
and expose a concrete order where even an independently chosen lift
is impossible.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

open MeasureTheory Exterior
variable {u : X → ℝ} {Y : Set X} {μ : ℕ}

variable {O : TopologicalSpace.Opens X} {V : Set O} {v : O → ℝ}


theorem FailureOrders.first_failure {hY : IsCompact (supportOf A D)} {d : ℕ}
    (he : FailureOrders h hd hY d)
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W) (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0))
    (hτ : Line.Generates τ₀) :
    let P := Line.comparisonModule h hd ho hc b
    ∃! m : ℕ, 1 ≤ m ∧ m ≤ mMax D hY * (d+1) - 1 ∧
      (¬ ∃ τ : Line.H0 (P m), Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = τ₀) ∧
      ∀ j, (∃ τ : Line.H0 (P j), Line.Generates τ ∧ restrictComparison h hd ho hc b j τ = τ₀) ↔
        j < m := by
  intro P
  obtain ⟨e,⟨hp,hq⟩,_⟩ := he.2.2.2 ho hc b τ₀ hτ
  obtain ⟨he',_,hh,_,_,hj,_⟩ := hq
  have hle := hh.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ he')) _)
  refine ⟨e.1,⟨hp,hle,fun h' => (lt_irrefl _) ((hj _).mp h'),hj⟩,?_⟩
  rintro m ⟨_,_,_,hm⟩
  exact le_antisymm (le_of_not_gt fun hlt => lt_irrefl _ ((hj _).mp ((hm _).mpr hlt)))
    (le_of_not_gt fun hlt => lt_irrefl _ ((hm _).mp ((hj _).mpr hlt)))

omit [T2Space X] [SecondCountableTopology X] in
theorem psh_to_open (hU : IsOpen U) :
    let g := Atlas.open_pure h O
    letI := h.charted
    letI := g.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u U → Plurisubharmonic h u U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (u ∘ Subtype.val) (Shrink.inside O U) ∧
        Plurisubharmonic g (u ∘ Subtype.val) (Shrink.inside O U) := by
  intro g
  let := h.charted
  let := g.charted
  intro hs hp
  have he := (smooth_psh_iff h hU).mpr ⟨hs,hp⟩
  refine (smooth_psh_iff g (hU.preimage continuous_subtypeVal)).mp ⟨?_,?_⟩
  · intro x hx
    have ht := (Native.open_jet h u x).1.mpr (he.at_point hU hx)
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff]
    simp only [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
      contDiffWithinAt_univ]
    exact ⟨ht.continuous,ht⟩
  · intro x hx
    rw [(Native.open_jet h u x).2.2]
    exact he.semipos _ hx

end DivisorNeighborhoods.VersionSeven
