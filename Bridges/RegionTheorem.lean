module

public import Bridges.OrientedDomain

/-!
# The punctured domain is open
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

namespace Region

omit [∀ y, NormedSpace ℂ (V y)] [SigmaCompactSpace M] in
theorem open_embedding (r : Region σ p K) (hY : IsCompact {y | σ y = 0}) :
    Topology.IsOpenEmbedding p := by
  have he : range p = ({y | σ y = 0} ∪ range p) \ {y | σ y = 0} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Or.inr (mem_range_self x),r.nonzero x⟩
    · exact fun h => h.1.resolve_left h.2
  exact ⟨r.embedding,he.symm ▸ r.openSet.sdiff hY.isClosed⟩

end Region
end DivisorNeighborhoods.Kahler
