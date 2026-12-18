module

public import Bridges.BandBounds
public import Bridges.FluxIntegral

/-!
# The coefficient used in the real integral is a trace expression

This argument works for any Kähler form on a manifold modeled on
complex n-space, including the restriction to an open submanifold.
It does not depend on a choice of unitary frame.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Forms Transfer Coefficients MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal


open scoped TangentNorm

variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [IsManifold 𝓘(ℂ,H n) ∞ M] {u : M → ℝ} {x : M}

theorem squareCoefficient_trace (Ω : Kahler.Form (H n) M)
    (hn : 2 ≤ n) (hu : SmoothAt (H n) u x) :
    Ω.squareCoefficient u x = mixedDensity (covariant (Ω.toBackground.coeff x x))
      (hessianMatrix n u x) (hessianMatrix n u x) := by
  let A := covariant (Ω.toBackground.coeff x x)
  let P := A⁻¹ * hessianMatrix n u x
  let c := ((n-2).factorial : ℂ) * traceProduct P P
  have ha := Ω.toBackground.pos x
  have e := mixed_covariant hn (covariant_pos ha) hu.real hu.real
  rw [remark_1_25_volume (covariant_pos ha),map_smul,map_pow,
    covariant_realize ha.toReal11,hessian_covariant hu] at e
  have h := congrArg (pull (chartDifferential (H n) x)) e
  rw [map_mul,map_mul,map_pow,map_smul,map_smul,map_pow,Ω.restore_omega,
    pull_put] at h
  have hh := Ω.square_eq (by rw [dimension]; exact hn) hu
  rw [dimension] at hh
  have eq : (Ω.squareCoefficient u x : ℂ) • Ω.volumeAt x = c • Ω.volumeAt x := by
    rw [← hh, Kahler.Form.volumeAt,dimension]
    exact h
  have hz : ((Ω.squareCoefficient u x : ℂ) - c) • Ω.volumeAt x = 0 := by
    exact (sub_smul (Ω.squareCoefficient u x : ℂ) c (Ω.volumeAt x)).trans (sub_eq_zero.mpr eq)
  have ec := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (Ω.volumeAt_ne_zero x))
  exact congrArg Complex.re ec

variable [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {p : X → M}

theorem zero_of_matrix (Ω : Kahler.Form (H n) M)
    (hn : 2 ≤ n) (hv : Ω.IsVolume p ν) (hcont : Continuous p)
    (hu : Regular (H n) p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi (H n) u (p x)) v)
    (hm : (∫⁻ x, ENNReal.ofReal (mixedDensity (matrixField Ω.toBackground p x)
      (hessianMatrix n u (p x)) (hessianMatrix n u (p x))) ∂ν) = 0) :
    Ω.ZeroMass p u ν := by
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  have : ν.IsOpenPosMeasure := hv.2.1
  have hc := ENNReal.continuous_ofReal.comp (hv.continuous_coefficient hcont hn' hu)
  have hm' : (∫⁻ x, ENNReal.ofReal (Ω.squareCoefficient u (p x)) ∂ν) = 0 := by
    simp_rw [fun x => squareCoefficient_trace Ω hn (hu x)]
    exact hm
  have ha := (lintegral_eq_zero_iff hc.measurable).mp hm'
  have hz (x : X) : Ω.squareCoefficient u (p x) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (congrFun (Measure.eq_of_ae_eq ha hc continuous_const) x))
      (Ω.coefficient_nonneg (hu x) (hp x))
  have hw (x : X) : put (leviForm (H n) u (p x)) * (put (leviForm (H n) u (p x)) *
      put (Ω.sectionForm (p x)) ^ (Module.finrank ℂ (H n) - 2)) = 0 := by
    rw [Ω.square_eq hn' (hu x),hz,Complex.ofReal_zero,zero_smul]
  refine ⟨hm',?_,?_,hz,hw,fun x => (Ω.square_zero_iff hn' (hu x) (hp x)).mp (hw x)⟩
  · rw [show Ω.squareCoefficient u ∘ p = (fun _ => (0 : ℝ)) from funext hz]
    exact integrable_zero _ _ _
  · simp [hz]

end DivisorNeighborhoods.Lecture
