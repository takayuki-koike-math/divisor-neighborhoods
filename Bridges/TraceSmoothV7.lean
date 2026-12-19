module

public import Bridges.TraceConclusionV7
public import Bridges.Intrinsic

/-!
# Smoothness of the curvature trace in the Poisson step of §2

Use the single insertion formula for Λω and a fixed top coefficient
in each chart. This avoids differentiating the pointwise choice of a
unitary coframe. The normalized curvature is iΘ/(2π).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 50000

variable {n : ℕ} {X : Type} [TopologicalSpace X]

section Coefficients

private theorem smooth_product {p d : ℕ} {f : H n → Piece (H n) p}
    {w : H n → Piece (H n) 2} {x : H n}
    (hf : ContDiffAt ℝ ∞ f x) (hw : ContDiffAt ℝ ∞ w x)
    (r : ℕ) (s : Fin d → H n) :
    ContDiffAt ℝ ∞ (fun y => part d (put (f y) * put (w y) ^ r) s) x := by
  let : Ring (Total (H n)) := inferInstance
  induction r generalizing p with
  | zero =>
    simp only [pow_zero,mul_one]
    by_cases he : p = d
    · subst p
      simp only [part_put]
      let ev : Piece (H n) d →L[ℝ] ℂ :=
        { toFun := fun a => a s
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := by fun_prop }
      exact ev.contDiff.contDiffAt.comp x hf
    · simp only [part_other he]
      exact contDiffAt_const
  | succ r ih =>
    have he (y : H n) : put (f y) * put (w y) ^ (r+1) =
        put (wedge (f y) (w y)) * put (w y) ^ r := by
      rw [pow_succ',← mul_assoc (put (f y)) (put (w y)),put_mul]
    simp_rw [he]
    apply ih (f := fun y => wedge (f y) (w y))
    change ContDiffAt ℝ ∞ (fun y => wedgeRealCLM (f y) (w y)) x
    have hL : ContDiff ℝ ∞ (wedgeRealCLM (E := H n) (p := p) (q := 2)) :=
      ContinuousLinearMap.contDiff _
    exact (hL.contDiffAt.comp x hf).clm_apply hw

/-- The matrix trace of the normalized curvature. -/
def curvatureTrace [ChartedSpace (H n) X] (k : Background (H n) X) (α : X → Piece (H n) 2) (x : X) : ℝ :=
  (((covariant (k.coeff x x))⁻¹ * covariant (α x)).trace).re

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    {I : Type} {U : I → Set X} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (g : Reference L)
    (k : Background (H n) X)

private theorem trace_in_chart (hn : 1 ≤ n) {x y : X}
    (hy : x ∈ (chartAt (H n) y).source) (α : Piece (H n) 2)
    (hα : g.curvature cover x = α.compContinuousLinearMap (change (H n) x y)) :
    put α * put (k.coeff y x) ^ (n-1) =
      (((n-1).factorial : ℂ) *
        ((covariant (k.coeff x x))⁻¹ * covariant (g.curvature cover x)).trace) •
          divided (put (k.coeff y x)) n := by
  let F := change (H n) x y
  obtain ⟨G,hG⟩ := F.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (change_surjective hy))
  apply pull_injective F (LinearMap.toContinuousLinearMap G)
    (ContinuousLinearMap.coe_injective hG)
  have hw : pull F (put (k.coeff y x)) = put (k.coeff x x) := by
    rw [pull_put,← k.transport x y hy]
  have ha : pull F (put α) = put (g.curvature cover x) := by rw [pull_put,← hα]
  rw [map_mul,ha,map_pow,hw,divided,map_smul,map_smul,map_pow,hw]
  let b := k.frame (LinearEquiv.refl ℂ (H n)) x
  have he : Kahler.omega b = k.coeff x x := k.frame_spec _ _
  have e := trace_covariant hn (covariant_pos (omega_positive b)) (g.curvature_real cover x)
  rw [covariant_realize (omega_positive b).toReal11,volume_covariant,vol,
    Fintype.card_fin,he] at e
  exact e

/-- Compute Λω in a fixed chart as a ratio of two smooth
coefficients. The denominator is nonzero at the center. -/
theorem curvatureTrace_smooth (hn : 1 ≤ n) (hk : k.IsKahler) :
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (curvatureTrace k (g.curvature cover)) := by
  let : Ring (Total (H n)) := inferInstance
  intro x
  let c := chartAt (H n) x
  let z := c x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hz := c.map_source hx
  let w := k.coeff x ∘ c.symm
  let a := ANNS.ManifoldExteriorDerivative.coordinate c (g.curvatureForm cover)
  have hw : ContDiffAt ℝ ∞ w z := hk.smooth x
  have ha : ContDiffAt ℝ ∞ a z := (g.curvature_smooth_closed cover x hz).1
  let b := k.frame (LinearEquiv.refl ℂ (H n)) x
  obtain ⟨v,s,hv,hs⟩ := volume_witness b
  let d := 2 * Fintype.card (Fin n)
  let f := fun u => part d (put (a u) * put (w u) ^ (n-1)) s
  let r := fun u => part d (divided (put (w u)) n) s
  have hf : ContDiffAt ℝ ∞ f z := smooth_product ha hw _ _
  have hr : ContDiffAt ℝ ∞ r z := by
    have e := smooth_product (f := fun _ => scalar (E := H n) 1) contDiffAt_const hw n s
    simp only [show put (scalar (E := H n) 1) = 1 from rfl,one_mul] at e
    simp only [r,divided,map_smul,ContinuousAlternatingMap.smul_apply]
    exact e.const_smul ((n.factorial : ℂ)⁻¹)
  have hone : r z = 1 := by
    have he : Kahler.omega b = w z := by
      change Kahler.omega b = k.coeff x (c.symm (c x))
      rw [c.left_inv hx]; exact k.frame_spec _ _
    have e : divided (put (w z)) n = vol b := by rw [vol,Fintype.card_fin,he]
    change part d (divided (put (w z)) n) s = 1
    rw [e,hv,part_put]
    exact hs
  have hne : r z ≠ 0 := by simp [hone]
  have hinv : ContDiffAt ℝ ∞ (fun u => (r u)⁻¹) z :=
    (contDiffAt_inv ℝ hne).comp z hr
  let N := ((n-1).factorial : ℂ)
  let F := fun u => ((N⁻¹ * f u) * (r u)⁻¹).re
  have hF : ContDiffAt ℝ ∞ F z :=
    Complex.reCLM.contDiff.contDiffAt.comp z ((contDiffAt_const.mul hf).mul hinv)
  have he : curvatureTrace k (g.curvature cover) ∘ c.symm =ᶠ[𝓝 z] F := by
    filter_upwards [c.open_target.eventually_mem hz,hr.continuousAt.eventually_ne hne] with u hu hu'
    have hcu := c.map_target hu
    obtain ⟨i,hi⟩ := cover (c.symm u)
    have hac : g.curvature cover (c.symm u) =
        (a u).compContinuousLinearMap (change (H n) (c.symm u) x) := by
      have hh := (g.curvature_near cover x hu hi).self_of_nhds
      have hl := (g.frameWeight_smooth hi).levi_change hcu
      rw [show chartAt (H n) x (c.symm u) = u from c.right_inv hu] at hl
      rw [g.curvature_frame cover hi]
      exact hl.trans (congrArg (fun D : Piece (H n) 2 =>
        D.compContinuousLinearMap (change (H n) (c.symm u) x)) hh.symm)
    have hEq := trace_in_chart cover g k hn hcu (a u) hac
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold F f
    rw [show w u = k.coeff x (c.symm u) from rfl,hEq,map_smul,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    change _ = (N⁻¹ * (N * _ * r u) * (r u)⁻¹).re
    rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hN,one_mul,
      mul_assoc, mul_inv_cancel₀ hu',mul_one]
    rfl
  have H' := hF.congr_of_eventuallyEq he
  rw [contMDiffAt_iff]
  refine ⟨(H'.continuousAt.comp (c.continuousAt hx)).congr ?_,?_⟩
  · filter_upwards [c.open_source.eventually_mem hx] with y hy
    exact congrArg (curvatureTrace k (g.curvature cover)) (c.left_inv hy)
  · exact H'.contDiffWithinAt

/-- The real inner product of two real (1,1)-forms in a Kähler
coframe, written in the original coordinates of the point. -/
def tensorPair (k : Background (H n) X)
    (α β : X → Piece (H n) 2) (x : X) : ℝ :=
  let G := (covariant (k.coeff x x))⁻¹
  ((G * covariant (β x) * (G * covariant (α x))).trace).re

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
theorem trace_difference (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) (α β : X → Piece (H n) 2)
    (ha : ∀ x, Real11 (α x)) (x : X) :
    traceIntegrand k b α β x =
      curvatureTrace k β x * curvatureTrace k α x - tensorPair k α β x := by
  have hi : (((covariant (k.coeff x x))⁻¹ * covariant (α x)).trace).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star _ = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (covariant_hermitian (ha x)).eq,
      (covariant_hermitian (k.pos x).toReal11).inv.eq,Matrix.trace_mul_comm]
  simp only [traceIntegrand, k.frame_spec, traceProduct, Complex.sub_re, Complex.mul_re,
    hi, mul_zero, sub_zero, curvatureTrace, tensorPair]

end Coefficients

open scoped InnerProductSpace
variable [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (Ω : TopologicalSpace.Opens X)

open Classical in
/-- The trace and the scalar test functions are extended by zero
to the ambient measure space in Lemma 2.1. -/
def extendScalar (f : Ω → ℝ) (x : X) : ℝ := if h : x ∈ Ω then f ⟨x,h⟩ else 0

theorem extendScalar_integral (f : Ω → ℝ) :
    (∫ x, extendScalar Ω f x ∂μ) = ∫ x, f x ∂μ.comap (Subtype.val : Ω → X) := by
  have hs := Ω.isOpen.measurableSet
  have e : (Ω : Set X).indicator (extendScalar Ω f) = extendScalar Ω f := by
    ext x
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,extendScalar,dite_eq_right hx]
  rw [← e,integral_indicator hs,← integral_subtype_comap hs]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [extendScalar])

theorem finite_volume [IsFiniteMeasureOnCompacts μ]
    (hk : IsCompact (closure (Ω : Set X))) :
    IsFiniteMeasure (μ.comap (Subtype.val : Ω → X)) := by
  constructor
  apply (comap_subtypeVal_apply Ω.isOpen.measurableSet μ univ).trans_lt
  apply lt_of_le_of_lt (measure_mono _) hk.measure_lt_top
  rintro x ⟨y,_,rfl⟩
  exact subset_closure y.property

section Pairing
variable [ChartedSpace (H n) Ω] (k : Background (H n) Ω)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] Lp ℝ 2 μ)

/-- The scalar trace and the tensor inner product are identified
separately with their pointwise geometric expressions. -/
theorem mixed_of_L2 (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) (α β : Ω → Piece (H n) 2)
    (ha : ∀ x, Real11 (α x)) (a z : E)
    (hta : ⇑(T a) =ᵐ[μ] extendScalar Ω (curvatureTrace k α))
    (htz : ⇑(T z) =ᵐ[μ] extendScalar Ω (curvatureTrace k β))
    (hi : Integrable (extendScalar Ω (tensorPair k α β)) μ)
    (he : ⟪a,z⟫_ℝ = ∫ x, extendScalar Ω (tensorPair k α β) x ∂μ) :
    mixed T a z = ∫ x, traceIntegrand k b α β x ∂μ.comap (Subtype.val : Ω → X) := by
  rw [mixed,L2.inner_def,he,← integral_sub (L2.integrable_inner (𝕜 := ℝ) (T a) (T z)) hi,
    ← extendScalar_integral]
  apply integral_congr_ae
  filter_upwards [hta,htz] with x h₁ h₂
  rw [h₁,h₂,Real.inner_apply]
  by_cases hx : x ∈ Ω
  · simp only [extendScalar,dite_eq_left hx,trace_difference k b α β ha]
    rw [mul_comm]
  · simp [extendScalar,hx]

end Pairing
end DivisorNeighborhoods.Trace
