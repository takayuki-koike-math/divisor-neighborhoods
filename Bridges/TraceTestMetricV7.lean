module

public import Bridges.TraceTestFormsV7

/-!
# The same Kähler trace on the domain and the ambient manifold
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

open Coefficients Forms
variable {n : ℕ}

open MetricFrame

section Scalar

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
    [SigmaCompactSpace Y] [ChartedSpace (H n) Y] [IsManifold 𝓘(ℂ,H n) ∞ Y]
    {ν : Measure Y} {k : Kahler.Background (H n) Y}
variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Y]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Y]
    {I : Type} {c : I → OpenPartialHomeomorph Y (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    (m : Kahler.Model C (id : Y → Y) ν k (LinearEquiv.refl ℂ (H n)))

omit [IsManifold 𝓘(ℂ,H n) ∞ Y] in
/-- The pointwise normalization of (2.1). This calculation works on
the ambient manifold without finiteness of its total volume. -/
theorem laplace_coefficient (hn : 1 ≤ n) {f : Y → ℝ}
    (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) (y : Y) :
    (4 * Real.pi / (n-1).factorial) *
      m.coeff (m.D.ddc (m.lift f) * m.Ω ^ (n-1)) y =
      (4 * Real.pi) * curvatureTrace k (levi (H n) f) y := by
  have hr : Regular (H n) (id : Y → Y) f := fun x => Coordinates.smooth_pull (hf x)
  have h := trace_covariant hn (covariant_pos (k.pos y)) (hr y).real
  let b := k.frame (LinearEquiv.refl ℂ (H n)) y
  have he : Kahler.omega b = k.coeff y y := k.frame_spec _ _
  have hv := volume_covariant b
  rw [he] at hv
  rw [covariant_realize (k.pos y).toReal11,hv,vol,Fintype.card_fin,he,id_eq] at h
  have hv' := m.normal y
  rw [Fintype.card_fin,m.kahler,id_eq] at hv'
  rw [Kahler.Model.coeff,map_mul,map_pow,m.kahler,m.ddc hr,id_eq,h,map_smul,hv',
    smul_eq_mul,mul_one]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    curvatureTrace]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

omit [IsManifold 𝓘(ℂ,H n) ∞ Y] in
include m in
theorem trace_continuous (hn : 1 ≤ n) {f : Y → ℝ}
    (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) :
    Continuous (fun y => (4 * Real.pi) * curvatureTrace k (levi (H n) f) y) := by
  simp_rw [← laplace_coefficient m hn hf]
  exact continuous_const.mul (m.continuous _)

variable {κ : Kahler.Form (H n) Y}
    (M : Kahler.Model C (id : Y → Y) ν κ.toBackground (LinearEquiv.refl ℂ (H n)))

include M in
theorem scalar_transfer (hn : 1 ≤ n) {g f : Y → ℝ}
    (hg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g) (hk : HasCompactSupport g)
    (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) :
    (∫ y, g y * ((4 * Real.pi) * curvatureTrace κ.toBackground (levi (H n) f) y) ∂ν) =
    ∫ y, f y * ((4 * Real.pi) * curvatureTrace κ.toBackground (levi (H n) g) y) ∂ν := by
  have e := (transfer_integral M (M.Ω ^ (n-1)) (M.d_omega_power _)
    (dc_power M _) g hg hk).2 f hf
  simp_rw [← laplace_coefficient M hn hf,← laplace_coefficient M hn hg]
  simp_rw [mul_left_comm (g _) (4 * Real.pi / ((n-1).factorial : ℝ)),
    mul_left_comm (f _) (4 * Real.pi / ((n-1).factorial : ℝ))]
  rw [integral_const_mul,integral_const_mul,e]

end Scalar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {Ω : TopologicalSpace.Opens X} [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]
    {κ : Kahler.Form (H n) Ω} {k : Kahler.Background (H n) X}

def inclusionChart (y : Ω) : H n → H n :=
  chartAt (H n) y.val ∘ Subtype.val ∘ (chartAt (H n) y).symm

/-- The atlas on Ω and the ambient atlas are separate Lean parameters.
In v7 the inclusion is holomorphic and ω on Ω is the restriction of ω on X. -/
structure Restriction (k : Kahler.Background (H n) X) (κ : Kahler.Form (H n) Ω) : Prop where
  holo : ∀ y : Ω, AnalyticAt ℂ (inclusionChart y) (chartAt (H n) y y)
  metric : ∀ y : Ω, κ.toBackground.coeff y y =
    (k.coeff y.val y.val).compContinuousLinearMap
      (fderiv ℝ (inclusionChart y) (chartAt (H n) y y))

theorem Restriction.restrict_levi (hr : Restriction k κ)
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (g ∘ (Subtype.val : Ω → X)) ∧
    ∀ y : Ω, levi (H n) (g ∘ Subtype.val) y =
        (levi (H n) g y.val).compContinuousLinearMap
          (fderiv ℝ (inclusionChart y) (chartAt (H n) y y)) := by
  suffices h : ∀ y : Ω, ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (g ∘ Subtype.val) y ∧
      levi (H n) (g ∘ Subtype.val) y =
        (levi (H n) g y.val).compContinuousLinearMap
          (fderiv ℝ (inclusionChart y) (chartAt (H n) y y)) from ⟨fun y => (h y).1,fun y => (h y).2⟩
  intro y
  let c := chartAt (H n) y
  let d := chartAt (H n) y.val
  have hy : y ∈ c.source := mem_chart_source _ _
  have hx : y.val ∈ d.source := mem_chart_source _ _
  have he : inclusionChart y (c y) = d y.val := congrArg (fun z : Ω => d z.val) (c.left_inv hy)
  have ht := (c.continuousAt_symm (c.map_source hy)).tendsto
  rw [c.left_inv hy] at ht
  have eq : localFn (H n) (g ∘ Subtype.val) y =ᶠ[𝓝 (c y)]
      localFn (H n) g y.val ∘ inclusionChart y := by
    filter_upwards [ht.eventually ((d.open_source.preimage continuous_subtypeVal).eventually_mem hx)]
      with z hz
    exact congrArg g (d.left_inv (show (c.symm z).val ∈ d.source from hz)).symm
  have hs : SmoothAt (H n) g y.val := Coordinates.smooth_pull (hg _)
  have hv : ContDiffAt ℝ ∞ (localFn (H n) g y.val) (inclusionChart y (c y)) := he.symm ▸ hs
  have hu : SmoothAt (H n) (g ∘ Subtype.val) y :=
    (hv.comp _ (hr.holo y).restrictScalars.contDiffAt).congr_of_eventuallyEq eq
  constructor
  · rw [contMDiffAt_iff]
    exact ⟨(hg.continuous.comp continuous_subtypeVal).continuousAt,
      (show ContDiffAt ℝ ∞ _ _ from hu).contDiffWithinAt⟩
  · unfold levi
    rw [Connection.ddc_congr eq,Connection.ddc_pullback (hr.holo y) (hv.of_le (by simp)),he]

theorem Restriction.restrict_test (hr : Restriction k κ) (hn : 1 ≤ n)
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (g ∘ (Subtype.val : Ω → X)) ∧
    ∀ y : Ω, curvatureTrace κ.toBackground (levi (H n) (g ∘ Subtype.val)) y =
      curvatureTrace k (levi (H n) g) y.val := by
  obtain ⟨hu,he⟩ := hr.restrict_levi hg
  refine ⟨hu,fun y => ?_⟩
  exact congrArg Complex.re (single_change hn (κ.toBackground.pos y) (k.pos y.val)
    (SmoothAt.real (Coordinates.smooth_pull (hu y))) (SmoothAt.real (Coordinates.smooth_pull (hg y.val)))
    (hr.metric y) (he y))

end DivisorNeighborhoods.Trace.Tensor

