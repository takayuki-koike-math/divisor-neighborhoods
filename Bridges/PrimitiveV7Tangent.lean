module

public import Bridges.EdgeSection

/-!
# Tangent-space connection forms of a family of germs

The function used at the evaluation point may vary from point to point.
Naturality concerns each germ prior to gluing.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Primitive
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open ANNS ManifoldExteriorDerivative Kahler Exterior Connection

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

local instance realStructure : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M

def part (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] (f : M → M → ℂ) : Section (E := E) (M := M) 1 :=
  fun x => (eta (f x ∘ (chartAt E x).symm) (chartAt E x x)).compContinuousLinearMap
    (chartDifferential E x)

def bar (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] (f : M → M → ℂ) : Section (E := E) (M := M) 1 :=
  fun x => (etaBar (f x ∘ (chartAt E x).symm) (chartAt E x x)).compContinuousLinearMap
    (chartDifferential E x)

omit [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] in
theorem bar_apply (f : M → M → ℂ) (y : M) (v : Fin 1 → TangentSpace 𝓘(ℝ,E) y) :
    bar E f y v = conj (part E f y v) := rfl

/-- Pulling any one of the germs into a chart and taking its connection
forms agrees with pulling back the tangent-space forms. -/
theorem coordinate_part (f : M → M → ℂ) (y : M) {z : E}
    (hz : z ∈ (chartAt E y).target)
    (hs : ContDiffAt ℝ ∞ (f ((chartAt E y).symm z) ∘ (chartAt E y).symm) z) :
    let c := chartAt E y
    coordinate c (part E f) z = eta (f (c.symm z) ∘ c.symm) z ∧
    coordinate c (bar E f) z = etaBar (f (c.symm z) ∘ c.symm) z := by
  intro c
  let x := c.symm z
  let d := chartAt E x
  let t := d ∘ c.symm
  have hx : x ∈ d.source := mem_chart_source E x
  have hy : x ∈ c.source := c.map_target hz
  have he : c x = z := c.right_inv hz
  have ht : AnalyticAt ℂ t z := he ▸ Gluing.analytic_change hy hx
  have ht' : AnalyticAt ℂ (c ∘ d.symm) (d x) := Gluing.analytic_change hx hy
  have hd : fderiv ℝ t z = (chartDifferential E x).comp
      (ChartTangentMaps.inverseTangent c z) :=
    chart_comp_fderiv d (IsManifold.chart_mem_maximalAtlas x) c.symm hx
      ((ChartTangentMaps.chart_mdifferentiable c (IsManifold.chart_mem_maximalAtlas y)).mdifferentiableAt_symm hz)
  have hf : f x ∘ c.symm =ᶠ[𝓝 z] (f x ∘ d.symm) ∘ t := by
    filter_upwards [(c.continuousAt_symm hz).eventually (d.open_source.eventually_mem hx)] with u hu
    exact congrArg (f x) (d.left_inv hu).symm
  have hg : f x ∘ d.symm =ᶠ[𝓝 (d x)] (f x ∘ c.symm) ∘ (c ∘ d.symm) := by
    filter_upwards [Coordinates.pull_eventually E x (c.open_source.eventually_mem hy)] with u hu
    exact congrArg (f x) (c.left_inv hu).symm
  have hds : DifferentiableAt ℝ (f x ∘ d.symm) (t z) := by
    apply DifferentiableAt.congr_of_eventuallyEq _ hg
    apply DifferentiableAt.comp _ _ (ht'.differentiableAt.restrictScalars ℝ)
    rw [Function.comp_apply,d.left_inv hx,he]
    exact hs.differentiableAt (by simp)
  obtain ⟨h₁,h₂⟩ := eta_pullback ht.differentiableAt hds
  have heq : dbarCLM (f x ∘ c.symm) z = dbarCLM ((f x ∘ d.symm) ∘ t) z := by
    rw [dbarCLM,dbarCLM,hf.fderiv_eq]
  have e₁ : eta (f x ∘ c.symm) z = eta ((f x ∘ d.symm) ∘ t) z := by
    rw [eta,eta,dbar,dbar,heq]
  have e₂ : etaBar (f x ∘ c.symm) z = etaBar ((f x ∘ d.symm) ∘ t) z := by
    rw [etaBar,etaBar,heq]
  rw [e₁,e₂,h₁,h₂,hd]
  exact ⟨rfl,rfl⟩

end DivisorNeighborhoods.Primitive
