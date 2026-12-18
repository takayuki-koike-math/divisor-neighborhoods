module

public import Bridges.RegionTheorem

/-!
# Approaching the divisor in the ambient manifold

The filter uses all neighborhoods of the closed support, restricted to
its complement. It is unchanged by passing to a smaller neighborhood.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Forms Transfer Filter Set MeasureTheory Gluing
open Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {E M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] {p : X → M} {k : Background E M}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {J F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    {σ : ∀ y, V y} {h : ContinuousMetric F V} {K : Set M} {Φ : M → ℝ}
    {m μ : ℕ} {D : Jet.DivisorData (E := E) {y | σ y = 0} m} {β : ℝ}
open Asymptotics Assembly

variable {Y U : Set M}

/-- Approach the support through its complement. -/
def punctured (Y : Set M) : Filter M := 𝓝ˢ Y ⊓ 𝓟 Yᶜ

omit [T2Space M] [SigmaCompactSpace M] in
theorem punctured_nontrivial : (punctured Y).NeBot ↔ ¬IsOpen Y := by
  rw [neBot_iff,punctured,Ne,inf_principal_eq_bot,compl_compl]
  exact not_congr (mem_nhdsSet_iff_forall.trans isOpen_iff_mem_nhds.symm)

omit [T2Space M] [SigmaCompactSpace M] in
theorem eventually_punctured (hU : IsOpen U) (hu : Y ⊆ U) :
    ∀ᶠ y in punctured Y, y ∈ U \ Y := by
  have h₁ : U ∈ punctured Y := inf_le_left (a := 𝓝ˢ Y) (b := 𝓟 Yᶜ) (hU.mem_nhdsSet.mpr hu)
  have h₂ : Yᶜ ∈ punctured Y := inf_le_right (a := 𝓝ˢ Y) (b := 𝓟 Yᶜ) (mem_principal_self _)
  exact inter_mem h₁ h₂

omit [∀ y, NormedSpace ℂ (V y)] [T2Space M] [SigmaCompactSpace M] in
theorem Region.map_nearZeros (r : Region σ p K) :
    map p (Metric.nearZeros σ p) = punctured {y | σ y = 0} := by
  let Y := {y | σ y = 0}
  have he : range p = (Y ∪ range p) ∩ Yᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Or.inr (mem_range_self x),r.nonzero x⟩
    · exact fun h => h.1.resolve_left h.2
  have hle : 𝓝ˢ Y ≤ 𝓟 (Y ∪ range p) := le_principal_iff.mpr
    (r.openSet.mem_nhdsSet.mpr subset_union_left)
  change map p (comap p (𝓝ˢ Y)) = 𝓝ˢ Y ⊓ 𝓟 Yᶜ
  rw [map_comap,he,← inf_principal,← inf_assoc,inf_eq_left.mpr hle]

omit [∀ y, NormedSpace ℂ (V y)] [T2Space M] [SigmaCompactSpace M] in
theorem Region.shrink (hK : IsCompact K) (hi : {y | σ y = 0} ⊆ interior K) :
    Region σ (Subtype.val : ↥(interior K \ {y | σ y = 0}) → M) K := by
  refine ⟨Topology.IsEmbedding.subtypeVal,fun x => x.property.2,?_,hK,fun x => interior_subset x.property.1⟩
  rw [Subtype.range_val,union_sdiff_self,union_eq_self_of_subset_left hi]
  exact isOpen_interior

end DivisorNeighborhoods.Kahler
