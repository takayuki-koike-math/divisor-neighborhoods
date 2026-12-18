module

public import Bridges.PrimitiveV7Patch

/-!
# Chern curvature and the complex potential in an adapted frame

The comparison uses the nonvanishing change of frame, including above the
singular locus. It works even at order one, where the curvature need not
vanish on the support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Reference
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open Kahler Exterior ANNS ManifoldExteriorDerivative Connection
attribute [local instance] Primitive.realStructure

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) (H : Reference L)

theorem curvature_potential (y : M) {i : J} (hi : y ∈ W i)
    {f : M → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y) (hn : f y ≠ 0)
    {g : E → ℂ} (hg : ∀ᶠ z in 𝓝 (chartAt E y y), ContDiffAt ℝ ∞ g z)
    (he : ∀ᶠ z in 𝓝 (chartAt E y y), Real.exp (2 * (g z).re) =
      H.r i ((chartAt E y).symm z) * ‖f ((chartAt E y).symm z)‖ ^ 2) :
    coordinate (chartAt E y) (H.curvatureForm cover) =ᶠ[𝓝 (chartAt E y y)] theta g := by
  let c := chartAt E y
  have hh := c.map_source (mem_chart_source E y)
  have hy := c.left_inv (mem_chart_source E y)
  have h₁ := H.curvature_near cover y hh (show c.symm (c y) ∈ W i by rwa [hy])
  have h₂ := Coordinates.analytic_pull hf
  filter_upwards [h₁,c.open_target.eventually_mem hh,hg,h₂.eventually_analyticAt,
    Coordinates.pull_eventually E y ((L.isOpen i).eventually_mem hi),
    Coordinates.pull_eventually E y (hf.continuousAt.eventually_ne hn),
    eventually_eventually_nhds.mpr he] with z hcz hz hs hft hzi hzn hze
  let a := H.r i ∘ c.symm
  let b := fun t => Real.exp (2 * (g t).re)
  have ha : ContDiffAt ℝ ∞ a z :=
    (((H.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hzi)).comp z
      (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz))).contDiffAt
  have hb : (fun t => -Real.log (b t)) = metricWeight g := by
    funext t
    dsimp [b,metricWeight]
    rw [Real.log_exp,neg_mul]
  have ht := levi_log_mul (E := E) (b := b) ha.contMDiffAt (H.pos i _ hzi)
    (hft.contDiffAt.contMDiffAt) hzn hze
  rw [hcz,theta_eq_ddc (hs.of_le (by simp)),← hb]
  exact ht.symm

variable {η ξ : Section (E := E) (M := M) 1}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
/-- Coordinate formula with the actual two scalar one-forms. -/
theorem curvature_d_pair (y : M) {g : E → ℂ}
    (hc : coordinate (chartAt E y) (H.curvatureForm cover) =ᶠ[𝓝 (chartAt E y y)] theta g)
    (h₁ : coordinate (chartAt E y) η =ᶠ[𝓝 (chartAt E y y)] eta g)
    (h₂ : coordinate (chartAt E y) ξ =ᶠ[𝓝 (chartAt E y y)] etaBar g) :
    ∀ᶠ z in 𝓝 (chartAt E y y), coordinate (chartAt E y) (H.curvatureForm cover) z =
      (2 * Real.pi)⁻¹ • extDeriv (coordinate (chartAt E y) (η + ξ)) z := by
  have he : coordinate (chartAt E y) (η + ξ) =ᶠ[𝓝 (chartAt E y y)] eta g + etaBar g :=
    h₁.add h₂
  filter_upwards [hc,eventually_eventually_nhds.mpr he] with z hz hze
  rw [hz,theta,Filter.EventuallyEq.extDeriv_eq hze]

end DivisorNeighborhoods.Reference
