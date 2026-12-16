module

public import Bridges.Comparison
public import Bridges.Flat
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Local weights in the construction used in Lemma 4.1

In the lifted frames g_ki is 1 modulo w^q. The real part of a weighted
logarithm gives a metric weight. The complex-valued sum itself is w^q
times a smooth function. Taking its antiholomorphic derivative preserves
the whole power, including along a singular zero set.
-/

@[expose] public section
noncomputable section
open Set Filter Complex
open scoped ContDiff Topology
namespace DivisorNeighborhoods.Weights

variable {J M : Type*} [Fintype J]

def potential (ρ : J → M → ℝ) (g : J → M → ℂ) (x : M) : ℂ :=
  ∑ j, (ρ j x : ℂ) * Complex.log (g j x)

/-- Half of the logarithm of the squared metric coefficient. -/
theorem potential_re (ρ : J → M → ℝ) (g : J → M → ℂ) (x : M) :
    (potential ρ g x).re = ∑ j, ρ j x * Real.log ‖g j x‖ := by
  simp [potential, Complex.re_sum, Complex.mul_re, Complex.log_re]

def metricSq (ρ : J → M → ℝ) (g : J → M → ℂ) (x : M) : ℝ :=
  Real.exp (2 * (potential ρ g x).re)

theorem positive (ρ : J → M → ℝ) (g : J → M → ℂ) (x : M) :
    0 < metricSq ρ g x := Real.exp_pos _

/-- The cocycle law is needed only on active triple overlaps.
No branch identity for complex logarithms is assumed. -/
theorem metric_change (ρ : J → M → ℝ) (f g : J → M → ℂ) (x : M) (t : ℂ)
    (ht : t ≠ 0) (hs : ∑ j, ρ j x = 1)
    (h : ∀ j, ρ j x ≠ 0 → f j x ≠ 0 ∧ g j x = f j x * t) :
    metricSq ρ g x = metricSq ρ f x * ‖t‖ ^ 2 := by
  have he : (potential ρ g x).re = (potential ρ f x).re + Real.log ‖t‖ := by
    rw [potential_re, potential_re]
    calc
      _ = ∑ j, (ρ j x * Real.log ‖f j x‖ + ρ j x * Real.log ‖t‖) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : ρ j x = 0
        · simp [hj]
        obtain ⟨hf, hg⟩ := h j hj
        rw [hg, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hf) (norm_ne_zero_iff.mpr ht),
          mul_add]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [metricSq, metricSq, he, mul_add, Real.exp_add, two_mul (Real.log _),
    Real.exp_add, Real.exp_log (norm_pos_iff.mpr ht), sq]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : E} {w b g : E → ℂ} {q : ℕ}

/-- Analytic logarithmic divisibility at 1, valid also at zeros of w. -/
theorem log_factor (hq : 0 < q) (hw : AnalyticAt ℂ w p) (hp : w p = 0)
    (hb : AnalyticAt ℂ b p) (he : ∀ᶠ z in 𝓝 p, g z = 1 + w z ^ q * b z) :
    ∃ a : E → ℂ, AnalyticAt ℂ a p ∧
      ∀ᶠ z in 𝓝 p, Complex.log (g z) = w z ^ q * a z := by
  let f := fun z => 1 + w z ^ q * b z
  have hf : AnalyticAt ℂ f p := analyticAt_const.add ((hw.pow q).mul hb)
  have hf1 : f p = 1 := by simp [f, hp, zero_pow hq.ne']
  have hL := (analyticAt_clog (show f p ∈ slitPlane from hf1.symm ▸ one_mem_slitPlane)).dslope 1
  refine ⟨fun z => b z * dslope Complex.log 1 (f z), hb.mul (hL.comp hf), ?_⟩
  filter_upwards [he] with z hz
  have h := sub_smul_dslope Complex.log 1 (f z)
  rw [smul_eq_mul, Complex.log_one, sub_zero] at h
  rw [show g z = f z from hz, ← h, show f z - 1 = w z ^ q * b z by simp [f], mul_assoc]

/-- The logarithm of each normalized transition of the lifted jet is
divisible by the required power. This uses the analytic Nullstellensatz
and the actual jet representatives, without a global logarithm. -/
theorem log_of_transition [FiniteDimensional ℂ E] {S : Set E} {ι : Type}
    {m μ : ℕ} {x y z : S} (hm : 0 < m) (e : ∀ p : S, Comparison.Equation p m)
    {G : Jet.Generator (E := E) S (Ideals.orderFor m μ) ι}
    (A : Jet.Generator.ChartLift G y) (B : Jet.Generator.ChartLift G z)
    (ha : x.val ∈ A.lift.domain) (hb : x.val ∈ B.lift.domain)
    (t : E → ℂ) (ht : AnalyticAt ℂ t x.val)
    (he : Comparison.pointGerm t ht = (Jet.Generator.change A B x ha hb).val) :
    ∃ a : E → ℂ, AnalyticAt ℂ a x.val ∧ ∀ᶠ u in 𝓝 x.val,
      Complex.log (t u * B.lift.func u / A.lift.func u) =
        (e x).w u ^ (2 * μ + 1) * a u := by
  obtain ⟨b,hb',h⟩ := Comparison.transition_near hm e A B x ha hb t ht he
  refine log_factor (Nat.succ_pos _) (e x).analytic
    ((e x).zero_set.self_of_nhds.mp x.property) hb' ?_
  filter_upwards [h, A.lift.isOpen.mem_nhds ha] with u hu hu'
  exact (div_eq_iff (A.lift.nonzero u hu')).mpr (hu.trans (mul_comm _ _))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- A finite weighted logarithm. An inactive term vanishes on a neighborhood,
so no holomorphic continuation of an off-chart transition is needed. -/
theorem potential_factor (ρ : J → E → ℝ) (t : J → E → ℂ)
    (hρ : ∀ i, ContDiffAt ℝ ∞ (ρ i) p)
    (ht : ∀ i, (∀ᶠ z in 𝓝 p, ρ i z = 0) ∨
      ∃ a : E → ℂ, AnalyticAt ℂ a p ∧ ∀ᶠ z in 𝓝 p,
        Complex.log (t i z) = w z ^ q * a z) :
    ∃ f : E → ℂ, ContDiffAt ℝ ∞ f p ∧
      ∀ᶠ z in 𝓝 p, potential ρ t z = w z ^ q * f z := by
  have hs (i : J) : ∃ a : E → ℂ, ContDiffAt ℝ ∞ a p ∧
      ∀ᶠ z in 𝓝 p, (ρ i z : ℂ) * Complex.log (t i z) = w z ^ q * a z := by
    rcases ht i with hi | ⟨a,ha,hi⟩
    · refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
      filter_upwards [hi] with z hz
      simp [hz]
    · have hr : ContDiffAt ℝ ∞ (fun z => (ρ i z : ℂ)) p :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp p (hρ i)
      refine ⟨fun z => (ρ i z : ℂ) * a z, hr.mul ha.restrictScalars.contDiffAt, ?_⟩
      filter_upwards [hi] with z hz
      rw [hz, mul_left_comm]
  choose a ha he using hs
  refine ⟨fun z => ∑ i, a i z, ContDiffAt.sum (fun i _ => ha i), ?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  simp [potential, Finset.mul_sum, hz]

/-- Directional coefficient of the (0,1)-part of the differential. -/
def dbar (f : E → ℂ) (x v : E) : ℂ :=
  (fderiv ℝ f x v + I * fderiv ℝ f x (I • v)) / 2

/-- The antiholomorphic differential preserves w^q, exactly the step
needed before applying the real exterior derivative in Curvature.lean. -/
theorem dbar_factor {f a : E → ℂ} (hw : AnalyticAt ℂ w p)
    (ha : ContDiffAt ℝ ∞ a p) (hf : ∀ᶠ z in 𝓝 p, f z = w z ^ q * a z) :
    ∀ᶠ z in 𝓝 p, ∀ v, dbar f z v = w z ^ q * dbar a z v := by
  have hw' : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (w ^ q) z :=
    (hw.pow q).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have ha' := (ha.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [eventually_eventually_nhds.mpr hf, hw', ha'] with z hz hd hdz v
  have hreal := hd.hasFDerivAt.restrictScalars ℝ
  have hfg : f =ᶠ[𝓝 z] w ^ q * a := hz
  unfold dbar
  rw [hfg.fderiv_eq, fderiv_mul hreal.differentiableAt (hdz.differentiableAt one_ne_zero),
    hreal.fderiv]
  have he (u : E) : (fderiv ℂ (w ^ q) z).restrictScalars ℝ u = fderiv ℂ (w ^ q) z u := rfl
  simp only [add_apply, smul_apply, he, Pi.pow_apply, map_smul, smul_eq_mul]
  linear_combination (a z * fderiv ℂ (w ^ q) z v / 2) * Complex.I_sq


omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The principal logarithms are additive on a neighborhood of an
overlap point on the center. Both normalized transitions take value 1. -/
theorem log_mul_near {f t : E → ℂ} (hf : AnalyticAt ℂ f p) (hf₁ : f p = 1)
    (ht : AnalyticAt ℂ t p) (ht₁ : t p = 1) :
    ∀ᶠ z in 𝓝 p, Complex.log (f z * t z) = Complex.log (f z) + Complex.log (t z) := by
  have h₁ := (analyticAt_clog (show f p ∈ slitPlane from hf₁.symm ▸ one_mem_slitPlane)).comp hf
  have h₂ := (analyticAt_clog (show t p ∈ slitPlane from ht₁.symm ▸ one_mem_slitPlane)).comp ht
  have hh : ContinuousAt (fun z => (Complex.log (f z) + Complex.log (t z)).im) p :=
    Complex.continuous_im.continuousAt.comp (h₁.continuousAt.add h₂.continuousAt)
  have he : ∀ᶠ z in 𝓝 p, (Complex.log (f z) + Complex.log (t z)).im ∈
      Ioo (-Real.pi) Real.pi :=
    hh (Ioo_mem_nhds (by simp [hf₁,ht₁, Real.pi_pos]) (by simp [hf₁,ht₁, Real.pi_pos]))
  filter_upwards [he, hf.continuousAt.eventually_ne (by simp [hf₁] : f p ≠ 0),
    ht.continuousAt.eventually_ne (by simp [ht₁] : t p ≠ 0)] with z hz hzf hzt
  exact (show Complex.log (f z * t z) = Complex.log (Complex.exp
    (Complex.log (f z) + Complex.log (t z))) by rw [Complex.exp_add, exp_log hzf, exp_log hzt]).trans
      (Complex.log_exp hz.1 hz.2.le)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- On active triple overlaps the local potentials differ by a holomorphic
logarithm. Inactive terms need only vanish near the point of interest. -/
theorem potential_change (ρ : J → E → ℝ) (f g : J → E → ℂ) (t : E → ℂ)
    (ht : AnalyticAt ℂ t p) (ht₁ : t p = 1) (hs : ∀ᶠ z in 𝓝 p, ∑ j, ρ j z = 1)
    (h : ∀ j, (∀ᶠ z in 𝓝 p, ρ j z = 0) ∨ (AnalyticAt ℂ (f j) p ∧ f j p = 1 ∧
      ∀ᶠ z in 𝓝 p, g j z = f j z * t z)) :
    ∀ᶠ z in 𝓝 p, potential ρ g z = potential ρ f z + Complex.log (t z) := by
  have hh (j : J) : ∀ᶠ z in 𝓝 p,
      (ρ j z : ℂ) * Complex.log (g j z) = (ρ j z : ℂ) * Complex.log (f j z) +
        (ρ j z : ℂ) * Complex.log (t z) := by
    rcases h j with hj | ⟨hf, hf₁, hg⟩
    · filter_upwards [hj] with z hz
      simp [hz]
    filter_upwards [hg, log_mul_near hf hf₁ ht ht₁] with z hz he
    rw [hz, he, mul_add]
  filter_upwards [eventually_all.mpr hh, hs] with z hz hz'
  unfold potential
  simp_rw [hz]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hz', ofReal_one, one_mul]

/-- Equality of the local (0,1) coefficients on a neighborhood, evaluated
in the same chart. This also covers a singular point of the center. -/
theorem dbar_glue (ρ : J → E → ℝ) (f g : J → E → ℂ) (t : E → ℂ)
    (ht : AnalyticAt ℂ t p) (ht₁ : t p = 1) (hs : ∀ᶠ z in 𝓝 p, ∑ j, ρ j z = 1)
    (h : ∀ j, (∀ᶠ z in 𝓝 p, ρ j z = 0) ∨ (AnalyticAt ℂ (f j) p ∧ f j p = 1 ∧
      ∀ᶠ z in 𝓝 p, g j z = f j z * t z)) (hf : ContDiffAt ℝ ∞ (potential ρ f) p) :
    ∀ᶠ z in 𝓝 p, ∀ v, dbar (potential ρ g) z v = dbar (potential ρ f) z v := by
  have he := potential_change ρ f g t ht ht₁ hs h
  have hl := (analyticAt_clog (show t p ∈ slitPlane from ht₁.symm ▸ one_mem_slitPlane)).comp ht
  have hd := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [eventually_eventually_nhds.mpr he, hl.eventually_analyticAt, hd]
    with z hz hlz hdz v
  have hr := hlz.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hfg : potential ρ g =ᶠ[𝓝 z] potential ρ f + (Complex.log ∘ t) := hz
  unfold dbar
  rw [hfg.fderiv_eq, fderiv_add (hdz.differentiableAt one_ne_zero) hr.differentiableAt, hr.fderiv]
  have hreal (u : E) : (fderiv ℂ (Complex.log ∘ t) z).restrictScalars ℝ u =
      fderiv ℂ (Complex.log ∘ t) z u := rfl
  simp only [add_apply, hreal, map_smul, smul_eq_mul]
  linear_combination (fderiv ℂ (Complex.log ∘ t) z v / 2) * Complex.I_sq

end DivisorNeighborhoods.Weights
