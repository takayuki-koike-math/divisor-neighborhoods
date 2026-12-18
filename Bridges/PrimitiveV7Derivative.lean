module

public import Bridges.PrimitiveV7Divisor

/-!
# The displayed derivative of the factored connection

The calculation is in the exterior algebra of alternating forms on the
real tangent space and uses a complex-valued defining function.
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


open ANNS ANNS.ScalarExteriorProduct ManifoldExteriorDerivative Connection Curvature Exterior

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β α : E → OneForm E} {w : E → ℂ} {x : E} {q : ℕ}

theorem d_one (β : E → OneForm E) (x v u : E) :
    extDeriv β x ![v,u] = fderiv ℝ β x v ![u] - fderiv ℝ β x u ![v] := by
  have hr : Fin.removeNth (1 : Fin 2) ![v,u] = ![v] := by
    funext i
    fin_cases i
    rfl
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two,hr]
  ring

variable [FiniteDimensional ℝ E]

/-- The alternating-map version of the identity in the proof of Lemma 4.1. -/
theorem d_power (q : ℕ) (hw : DifferentiableAt ℝ w x) (hb : DifferentiableAt ℝ β x)
    (he : α =ᶠ[𝓝 x] (w ^ q) • β) :
    extDeriv α x =
      ((q : ℂ) * w x ^ (q - 1)) • wedge (asForm (fderiv ℝ w x)) (β x) +
      w x ^ q • extDeriv β x := by
  rw [he.extDeriv_eq]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  change extDeriv (w ^ q • β) x ![v 0,v 1] =
    ((q : ℂ) * w x ^ (q - 1)) * wedge (asForm (fderiv ℝ w x)) (β x) ![v 0,v 1] +
      w x ^ q * extDeriv β x ![v 0,v 1]
  rw [d_one,d_one,wedge_one_one,fderiv_smul (hw.pow _) hb,fderiv_pow _ hw,nsmul_eq_mul]
  change w x ^ q * fderiv ℝ β x (v 0) ![v 1] +
      (q * w x ^ (q - 1) * fderiv ℝ w x (v 0)) * β x ![v 1] -
    (w x ^ q * fderiv ℝ β x (v 1) ![v 0] +
      (q * w x ^ (q - 1) * fderiv ℝ w x (v 1)) * β x ![v 0]) =
    (q * w x ^ (q - 1)) *
      (fderiv ℝ w x (v 0) * β x ![v 1] - fderiv ℝ w x (v 1) * β x ![v 0]) + _
  ring

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M]
    {η : Section (E := E) (M := M) 1} {g : M → ℂ} {y : M}

theorem DivisibleAt.derivative (h : DivisibleAt g q η y)
    (hg : AnalyticAt ℂ (g ∘ (chartAt E y).symm) (chartAt E y y)) :
    let c := chartAt E y
    let w := g ∘ c.symm
    ∃ β : E → OneForm E, ∀ᶠ z in 𝓝 (c y), ContDiffAt ℝ ∞ β z ∧ Anti (β z) ∧
      coordinate c η z = w z ^ q • β z ∧
      extDeriv (coordinate c η) z =
        ((q : ℂ) * w z ^ (q-1)) • wedge (asForm (fderiv ℝ w z)) (β z) + w z ^ q • extDeriv β z := by
  intro c w
  obtain ⟨β,hβ,hh⟩ := h
  refine ⟨β,?_⟩
  filter_upwards [hβ,hh,eventually_eventually_nhds.mpr hh,hg.eventually_analyticAt] with z hz he he' hw
  exact ⟨hz.1,hz.2,he,d_power q (hw.differentiableAt.restrictScalars ℝ)
    (hz.1.differentiableAt (by simp)) he'⟩

end DivisorNeighborhoods.Primitive
