module

public import Bridges.Patching

/-!
# Scalar weights in the coordinates of a complex manifold

The local divisor equation and the normalized transitions are analytic in
the same coordinates in which one takes real derivatives of the partition.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

namespace DivisorNeighborhoods.Coordinates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Transport any local identity into the chart at its base point. -/
theorem pull_eventually (E : Type) [TopologicalSpace E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (x : M) {P : M → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ z in 𝓝 (chartAt E x x), P ((chartAt E x).symm z) := by
  have ht := ((chartAt E x).continuousAt_symm
    ((chartAt E x).map_source (mem_chart_source E x))).tendsto
  rw [(chartAt E x).left_inv (mem_chart_source E x)] at ht
  exact ht.eventually hp

variable {E M : Type} [NormedAddCommGroup E] [TopologicalSpace M] [ChartedSpace E M]

theorem scalar_pull {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {x : M} {f : M → 𝕜} (hf : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜) ∞ f x) :
    ContDiffAt 𝕜 ∞ (f ∘ (chartAt E x).symm) (chartAt E x x) := by
  rw [contMDiffAt_iff] at hf
  simp only [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
    contDiffWithinAt_univ] at hf
  exact hf.2

/-- Smooth pullback for the real partition functions. -/
theorem smooth_pull [NormedSpace ℝ E] {x : M} {f : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f x) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt E x).symm) (chartAt E x x) :=
  scalar_pull hf

/-- Oka's Cauchy theorem promotes local complex differentiability to
analyticity of the representative in the chosen coordinates. -/
theorem analytic_pull [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : M} {f : M → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    AnalyticAt ℂ (f ∘ (chartAt E x).symm) (chartAt E x x) := by
  have hd := ((scalar_pull hf).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hd
  apply Oka.Cauchy.analyticOnNhd_of_differentiableOn ho _ _ hx
  intro y hy
  exact (show ContDiffAt ℂ 1 _ y from hV hy).differentiableAt one_ne_zero
    |>.differentiableWithinAt

end DivisorNeighborhoods.Coordinates
