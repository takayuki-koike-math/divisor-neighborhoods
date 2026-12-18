module

public import Bridges.EdgeRadialPicard

/-!
# The outer boundary after an arbitrary lower truncation

Even if the truncation threshold is negative, the potential is locally
constant off a compact subset of the domain, and hence pluriharmonic.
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
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] {p : X → M} {u : M → ℝ} {U Y K : Set M}

theorem levi_of_constant {x : M} {a : ℝ} (he : ∀ᶠ z in 𝓝 x, u z = a) :
    levi E u x = 0 := by
  let e := chartAt E x
  have hx := mem_chart_source E x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have hh : localFn E u x =ᶠ[𝓝 (e x)] fun _ => a := ht.eventually he
  unfold levi
  rw [Connection.ddc_congr hh]
  apply ext₂
  intro v w
  rw [ddc_eval contDiffAt_const]
  simp

theorem OuterZero.truncate_levi (hz : OuterZero u U Y)
    (hY : IsClosed Y) (ho : IsOpen U) (hk : IsCompact (closure U)) (c : ℝ) :
    OuterLevi E (Cutoff.truncate c ∘ u) U Y := by
  obtain ⟨T,hT,hsub,hT'⟩ := hz.zero_off hY ho hk
  refine ⟨0,T,hT,hsub,?_⟩
  intro x hx hn
  refine ⟨Cutoff.truncate_nonneg _ _,levi_of_constant (a := Cutoff.truncate c 0) ?_⟩
  exact (hT' x hx hn).mono fun z he => congrArg (Cutoff.truncate c) he

end DivisorNeighborhoods.Kahler
