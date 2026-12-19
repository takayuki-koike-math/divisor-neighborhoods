module

public import Bridges.TraceCutoffV7
public import Bridges.TraceStokesV7

/-!
# The three multipliers in Lemma 2.3

Use the ambient volume form, a measurable tangent frame with the
Riemannian pairing, and compact Stokes. In particular the formula
against a product of tests is proved before passing to the graph.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Exterior Coefficients Filter Set MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]

namespace CutoffField

/-- A pointwise linear multiplier. Only its action on L² representatives
has to be measurable, since the chosen frame can change across charts. -/
structure Bounded (μ : Measure X) (B G : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  op : X → B →L[ℝ] G
  meas : ∀ u : Lp B 2 μ, AEStronglyMeasurable (fun x => op x (u x)) μ
  bound : ∃ L : ℝ, ∀ x y, ‖op x y‖ ≤ L * ‖y‖

namespace Bounded
variable {B G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Bounded μ B G)

theorem mem (u : Lp B 2 μ) : MemLp (fun x => F.op x (u x)) 2 μ := by
  obtain ⟨L,hL⟩ := F.bound
  exact ((Lp.memLp u).norm.const_mul L).mono' (F.meas u)
    (Eventually.of_forall fun x => hL x (u x))

def linear : Lp B 2 μ →ₗ[ℝ] Lp G 2 μ where
  toFun u := (F.mem u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(F.mem (u+v)).coeFn_toLp,
      Lp.coeFn_add ((F.mem u).toLp _) ((F.mem v).toLp _),
      (F.mem u).coeFn_toLp,(F.mem v).coeFn_toLp,Lp.coeFn_add u v] with x hx hy hu hv he
    rw [hx,hy,Pi.add_apply,hu,hv,he,Pi.add_apply,map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(F.mem (c • u)).coeFn_toLp,Lp.coeFn_smul c ((F.mem u).toLp _),
      (F.mem u).coeFn_toLp,Lp.coeFn_smul c u] with x hx hy hu he
    simp only [RingHom.id_apply]
    rw [hx,hy,Pi.smul_apply,hu,he,Pi.smul_apply,map_smul]

def mul : Lp B 2 μ →L[ℝ] Lp G 2 μ :=
  F.linear.mkContinuous F.bound.choose (by
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(F.mem u).coeFn_toLp] with x hx
    change ‖((F.mem u).toLp _) x‖ ≤ _
    rw [hx]
    exact F.bound.choose_spec x _)

theorem ae (u : Lp B 2 μ) : ⇑(F.mul u) =ᵐ[μ] fun x => F.op x (u x) :=
  (F.mem u).coeFn_toLp

end Bounded

variable (μ) [TopologicalSpace X] [OpensMeasurableSpace X]

def scalar (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) : Bounded μ G G where
  op x := f x • ContinuousLinearMap.id ℝ G
  meas u := hf.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
  bound := by
    obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max L 0,fun x y => ?_⟩
    change ‖f x • y‖ ≤ _
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases h : x ∈ tsupport f
    · exact (hL x h).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
      exact le_max_right _ _

variable {μ} {g : X → R} (hg : AEStronglyMeasurable g μ) (hb : ∃ L, ∀ x, ‖g x‖ ≤ L)

omit [TopologicalSpace X] [OpensMeasurableSpace X] [CompleteSpace R] in
def times (hg : AEStronglyMeasurable g μ) (hb : ∃ L, ∀ x, ‖g x‖ ≤ L) : Bounded μ ℝ R where
  op x := (ContinuousLinearMap.id ℝ ℝ).smulRight (g x)
  meas u := (Lp.aestronglyMeasurable u).smul hg
  bound := by
    obtain ⟨L,hL⟩ := hb
    refine ⟨L,fun x y => ?_⟩
    change ‖y • g x‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem adjoint_ae (u : Lp R 2 μ) :
    ⇑((times hg hb).mul.adjoint u) =ᵐ[μ] fun x => ⟪g x,u x⟫_ℝ := by
  let F : Bounded μ R ℝ :=
    { op := fun x => innerSL ℝ (g x)
      meas := fun v => hg.inner (Lp.aestronglyMeasurable v)
      bound := by
        obtain ⟨L,hL⟩ := hb
        exact ⟨L,fun x y => (norm_inner_le_norm (𝕜 := ℝ) (g x) y).trans
          (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))⟩ }
  have he : (times hg hb).mul.adjoint u = F.mul u := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(times hg hb).ae v,F.ae u] with x hv hu
    rw [hv,hu]
    change ⟪u x,v x • g x⟫_ℝ = ⟪⟪g x,u x⟫_ℝ,v x⟫_ℝ
    rw [real_inner_smul_right,Real.inner_apply,real_inner_comm (g x),mul_comm]
  rw [he]
  exact F.ae u

end CutoffField

variable {n : ℕ} [TopologicalSpace X] [ChartedSpace (H n) X]

omit [MeasurableSpace X] in
private theorem test_regular (f : smoothTests (H n) X) : Regular (H n) (id : X → X) f.val :=
  fun x => Coordinates.smooth_pull (f.val.contMDiff x)

omit [MeasurableSpace X] in
private theorem test_constant {f : smoothTests (H n) X} {x : X} {a : ℝ}
    (he : ∀ᶠ y in 𝓝 x, f.val y = a) :
    diff (H n) f.val x = 0 ∧ levi (H n) f.val x = 0 := by
  have he' : localFn (H n) f.val x =ᶠ[𝓝 (chartAt (H n) x x)] fun _ => a :=
    Coordinates.pull_eventually (H n) x he
  constructor
  · rw [diff,he'.fderiv_eq,fderiv_const_apply]
  · rw [levi,Connection.ddc_congr he']
    apply ext₂
    intro v w
    rw [ddc_eval contDiffAt_const]
    simp

def testProduct (v w : smoothTests (H n) X) : smoothTests (H n) X :=
  ⟨⟨fun x => v.val x * w.val x,v.val.contMDiff.mul w.val.contMDiff⟩,
    HasCompactSupport.mul_left (f := (v.val : X → ℝ)) w.property⟩

omit [MeasurableSpace X] in
theorem gradient_product (frame : X → R →L[ℝ] H n) (v w : smoothTests (H n) X) (x : X) :
    gradientField frame (testProduct v w) x =
      v.val x • gradientField frame w x + w.val x • gradientField frame v x := by
  have hd := fderiv_mul ((Coordinates.smooth_pull (v.val.contMDiff x)).differentiableAt (by simp))
    ((Coordinates.smooth_pull (w.val.contMDiff x)).differentiableAt (by simp))
  simp only [Function.comp_apply,(chartAt (H n) x).left_inv (mem_chart_source (H n) x)] at hd
  have he : diff (H n) (testProduct v w).val x =
      v.val x • diff (H n) w.val x + w.val x • diff (H n) v.val x := hd
  simp only [gradientField,he,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,
    map_add,map_smul]

variable [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X}
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))

/-- The pointwise metric convention in the chosen frame. The coefficient
is taken with respect to dVω. No differentiability of the frame is used. -/
structure MetricFrame (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [CompleteSpace R] where
  frame : X → R →L[ℝ] H n
  meas : ∀ f, AEStronglyMeasurable (gradientField frame f) μ
  pairing : ∀ v u x, ⟪gradientField frame v x,gradientField frame u x⟫_ℝ =
    (4 * Real.pi / (n-1).factorial) *
      m.coeff (m.D.d (m.lift v.val) * (m.D.dc (m.lift u.val) * m.Ω ^ (n-1))) x

namespace MetricFrame

def laplacian (u : smoothTests (H n) X) (x : X) : ℝ :=
  (4 * Real.pi / (n-1).factorial) *
    m.coeff (m.D.ddc (m.lift u.val) * m.Ω ^ (n-1)) x

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem lap_continuous (u : smoothTests (H n) X) : Continuous (laplacian m u) :=
  continuous_const.mul (m.continuous _)

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem lap_constant {u : smoothTests (H n) X} {x : X} {a : ℝ}
    (he : ∀ᶠ y in 𝓝 x, u.val y = a) : laplacian m u x = 0 := by
  rw [laplacian,Kahler.Model.coeff,map_mul,m.ddc (test_regular u),id_eq,(test_constant he).2,
    map_zero,zero_mul,map_zero,Complex.zero_re,mul_zero]

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem lap_compact (u : smoothTests (H n) X) : HasCompactSupport (laplacian m u) := by
  apply u.property.mono'
  intro x hx
  by_contra he
  exact hx (lap_constant m (notMem_tsupport_iff_eventuallyEq.mp he))

variable {m} (F : MetricFrame m R)

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem norm_continuous (u : smoothTests (H n) X) :
    Continuous (fun x => ‖gradientField F.frame u x‖) := by
  have he (x : X) : ‖gradientField F.frame u x‖ =
      Real.sqrt ((4 * Real.pi / (n-1).factorial) *
        m.coeff (m.D.d (m.lift u.val) * (m.D.dc (m.lift u.val) * m.Ω ^ (n-1))) x) := by
    rw [← F.pairing,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  simp_rw [he]
  exact (continuous_const.mul (m.continuous _)).sqrt

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem norm_compact (u : smoothTests (H n) X) :
    HasCompactSupport (fun x => ‖gradientField F.frame u x‖) := by
  apply u.property.mono'
  intro x hx
  by_contra he
  have hd := (test_constant (f := u) (notMem_tsupport_iff_eventuallyEq.mp he)).1
  apply hx
  simp [gradientField,hd]

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem bound (u : smoothTests (H n) X) : ∃ L, ∀ x, ‖gradientField F.frame u x‖ ≤ L := by
  obtain ⟨L,hL⟩ := (F.norm_compact u).exists_bound_of_continuousOn
    (F.norm_continuous u).continuousOn
  refine ⟨max L 0,fun x => ?_⟩
  by_cases h : x ∈ tsupport (fun z => ‖gradientField F.frame u z‖)
  · simpa only [norm_norm] using (hL x h).trans (le_max_left L 0)
  · exact (image_eq_zero_of_notMem_tsupport h).le.trans (le_max_right L 0)

theorem mem (u : smoothTests (H n) X) : MemLp (gradientField F.frame u) 2 μ :=
  ((F.norm_continuous u).memLp_of_hasCompactSupport (F.norm_compact u)).mono'
    (F.meas u) (Eventually.of_forall fun _ => le_rfl)

def grad : smoothTests (H n) X →ₗ[ℝ] Lp R 2 μ := testGradient F.frame F.mem

theorem grad_ae (u : smoothTests (H n) X) : ⇑(F.grad u) =ᵐ[μ] gradientField F.frame u :=
  (F.mem u).coeFn_toLp

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
/-- Integration by parts on X with primitive v dᶜu ∧ ω^(n−1).
This is the test identity for Δω with the normalization of (2.1). -/
theorem green (u v : smoothTests (H n) X) :
    (∫ x, ⟪gradientField F.frame v x,gradientField F.frame u x⟫_ℝ ∂μ) =
      -(∫ x, laplacian m u x * v.val x ∂μ) := by
  let a := m.D.dc (m.lift u.val) * m.Ω ^ (n-1)
  let b := m.D.ddc (m.lift u.val) * m.Ω ^ (n-1)
  have hd : m.D.d a = b := by
    unfold a
    rw [m.D.d_mul,m.d_omega_power,mul_zero,add_zero]
    rfl
  have hc (z : m.B) : IsCompact (m.rep.support (m.lift v.val * z)) := by
    apply m.compact_of_vanish v.property
    intro x hx
    rw [map_mul,m.value (test_regular v),id_eq,image_eq_zero_of_notMem_tsupport hx,
      Complex.ofReal_zero,put_scalar,map_zero,zero_mul]
  have hc' : IsCompact (m.rep.support (m.D.d (m.lift v.val) * a)) := by
    apply m.compact_of_vanish v.property
    intro x hx
    rw [map_mul,m.d (test_regular v),id_eq,
      (test_constant (f := v) (notMem_tsupport_iff_eventuallyEq.mp hx)).1,
      first,ContinuousLinearMap.comp_zero,map_zero,map_zero,zero_mul]
  have hs := m.rep.integration.stokes (hc a)
  rw [m.D.d_mul,m.even (test_regular v),hd,map_add] at hs
  change m.rep.functional (m.D.d (m.lift v.val) * a) + m.rep.functional (m.lift v.val * b) = 0 at hs
  rw [m.integral _ hc',m.integral _ (hc b),
    ← eq_neg_iff_add_eq_zero] at hs
  change (∫ x, m.coeff (m.D.d (m.lift v.val) * a) x ∂μ) =
    -(∫ x, m.coeff (m.lift v.val * b) x ∂μ) at hs
  simp_rw [F.pairing]
  rw [integral_const_mul,hs,mul_neg,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [m.lift_mul (test_regular v),id_eq]
  change _ = (4 * Real.pi / (n-1).factorial) * m.coeff b x * v.val x
  ring

open CutoffField

omit [T2Space X] [SigmaCompactSpace X] in
private theorem inclusion_ae (v : smoothTests (H n) X) :
    ⇑(testInclusion μ v) =ᵐ[μ] (v.val : X → ℝ) := (test_memLp μ v).coeFn_toLp

def firstField (f : smoothTests (H n) X) := times (F.meas f) (F.bound f)
def lapField (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))
    (f : smoothTests (H n) X) := scalar μ ℝ (lap_continuous m f) (lap_compact m f)

theorem first_ae (f v : smoothTests (H n) X) :
    ⇑((F.firstField f).mul (testInclusion μ v)) =ᵐ[μ]
      fun x => v.val x • gradientField F.frame f x := by
  filter_upwards [(F.firstField f).ae (testInclusion μ v),inclusion_ae (μ := μ) v] with x hx hv
  rw [hx,hv]
  rfl

theorem divergence (f v w : smoothTests (H n) X) :
    ⟪F.grad v,(F.firstField f).mul (testInclusion μ w)⟫_ℝ +
      ⟪(F.firstField f).mul (testInclusion μ v),F.grad w⟫_ℝ =
      -⟪(lapField m f).mul (testInclusion μ v),testInclusion μ w⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine Eq.trans ?_ ((F.green f (testProduct v w)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [F.grad_ae v,F.grad_ae w,F.first_ae f w,F.first_ae f v] with x hv hw hfw hfv
    rw [hv,hw,hfw,hfv,gradient_product,inner_add_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm (gradientField F.frame w x) (gradientField F.frame f x),add_comm]
  · congr 1
    apply integral_congr_ae
    filter_upwards [(lapField m f).ae (testInclusion μ v),inclusion_ae (μ := μ) v,
      inclusion_ae (μ := μ) w] with x hx hv hw
    rw [hx,hv,hw,Real.inner_apply]
    exact (mul_assoc (laplacian m f x) (v.val x) (w.val x)).symm

variable {Ω : TopologicalSpace.Opens X} (s : SteinCover n Ω) (j : s.ι)

/-- All three operators are made from the same cutoff on the ambient
manifold. In particular there is no regularity assumption on ∂Ω. -/
def operators : CutoffOperators s j μ F.grad :=
  let f : smoothTests (H n) X := ⟨⟨s.χ j,s.smooth j⟩,(s.support j).1⟩
  let χ := scalar μ R (s.smooth j).continuous (s.support j).1
  { forms := χ.mul
    first := (F.firstField f).mul
    lap := (lapField m f).mul
    symmetric := by
      intro a b
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [χ.ae a,χ.ae b] with x ha hb
      rw [ha,hb]
      change ⟪s.χ j x • a x,b x⟫_ℝ = ⟪a x,s.χ j x • b x⟫_ℝ
      rw [real_inner_smul_left,real_inner_smul_right]
    constant := by
      intro a b
      filter_upwards [adjoint_ae (F.meas f) (F.bound f) a,(lapField m f).ae b] with x ha hb
      intro h
      have he : ∀ᶠ y in 𝓝 x, f.val y = 1 := h
      rw [firstField,ha,hb]
      change _ ∧ laplacian m f x * b x = 0
      simp [gradientField,(test_constant he).1,lap_constant m he]
    product := by
      intro v
      apply Lp.ext
      filter_upwards [F.grad_ae (s.cutTest j v),Lp.coeFn_add (χ.mul (F.grad v))
        ((F.firstField f).mul (testInclusion μ v)),χ.ae (F.grad v),F.grad_ae v,
        F.first_ae f v] with x hc ha hχ hv hf
      rw [hc,ha,Pi.add_apply,hχ,hv,hf]
      exact gradient_product F.frame f v x
    divergence := F.divergence f }

end MetricFrame
end DivisorNeighborhoods.Trace
