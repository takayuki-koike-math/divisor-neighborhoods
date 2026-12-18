module

public import Bridges.Curvature
public import Bridges.Weights

/-!
# A local connection and its curvature for Lemma 4.1

A complex potential gives a real connection form. Its normalized exterior
derivative depends only on the real metric weight. The vanishing estimate
is local in the potential and uniform on a compact set.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate
namespace DivisorNeighborhoods.Connection
open Curvature (OneForm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {K : Set E} {p : E} {F A w : E → ℂ}

/-- The complex structure acting on the real tangent space. -/
def J (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : E →L[ℝ] E :=
  I • ContinuousLinearMap.id ℝ E

/-- The complex-valued antiholomorphic part of the real differential. -/
def dbarCLM (F : E → ℂ) (x : E) : E →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (fderiv ℝ F x + I • (fderiv ℝ F x).comp (J E))

def asForm : (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] OneForm E :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

/-- The (0,1)-form with directional coefficients from Weights. -/
def dbar (F : E → ℂ) (x : E) : OneForm E := asForm (dbarCLM F x)

def eta (F : E → ℂ) (x : E) : OneForm E := (-I) • dbar F x

def etaBar (F : E → ℂ) (x : E) : OneForm E :=
  asForm (conjCLE.toContinuousLinearMap.comp ((-I) • dbarCLM F x))

theorem dbar_apply (F : E → ℂ) (x : E) (v : Fin 1 → E) :
    dbar F x v = Weights.dbar F x (v 0) := by
  change (2 : ℂ)⁻¹ * (fderiv ℝ F x (v 0) + I * fderiv ℝ F x (I • v 0)) = _
  rw [Weights.dbar, div_eq_mul_inv, mul_comm]

theorem eta_apply (F : E → ℂ) (x : E) (v : Fin 1 → E) :
    eta F x v = -I * Weights.dbar F x (v 0) := by
  change -I * dbar F x v = _
  rw [dbar_apply]

theorem etaBar_apply (F : E → ℂ) (x : E) (v : Fin 1 → E) :
    etaBar F x v = conj (eta F x v) := rfl

/-- Type (0,1) of the connection summand for the complex structure J. -/
theorem eta_J (F : E → ℂ) (x : E) (v : Fin 1 → E) :
    eta F x (J E ∘ v) = -I * eta F x v := by
  rw [eta_apply, eta_apply, Function.comp_apply]
  change -I * Weights.dbar F x (I • v 0) = _
  unfold Weights.dbar
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  linear_combination (-I * fderiv ℝ F x (I • v 0) / 2) * Complex.I_sq

/-- The conjugate summand has type (1,0). -/
theorem etaBar_J (F : E → ℂ) (x : E) (v : Fin 1 → E) :
    etaBar F x (J E ∘ v) = I * etaBar F x v := by
  rw [etaBar_apply, etaBar_apply, eta_J, map_mul, map_neg, Complex.conj_I, neg_neg]

variable {n : ℕ∞ω}

theorem contDiffAt_dbarCLM (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (dbarCLM F) p := by
  have h := hF.fderiv_right (m := n) le_rfl
  exact (h.add ((h.clm_comp contDiffAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹

theorem contDiffAt_dbar (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (dbar F) p :=
  (asForm (E := E)).contDiff.contDiffAt.comp p (contDiffAt_dbarCLM hF)

theorem contDiffAt_eta (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (eta F) p :=
  (contDiffAt_dbar hF).const_smul (-I)

theorem contDiffAt_etaBar (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (etaBar F) p :=
  (asForm (E := E)).contDiff.contDiffAt.comp p
    ((contDiffAt_const (c := conjCLE.toContinuousLinearMap)).clm_comp
      ((contDiffAt_dbarCLM hF).const_smul (-I)))

theorem smooth_eta (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (eta F) p ∧ ContDiffAt ℝ ∞ (etaBar F) p :=
  ⟨contDiffAt_eta (by simpa using hF), contDiffAt_etaBar (by simpa using hF)⟩

/-- The real metric weight is the negative logarithm of the squared metric. -/
def metricWeight (F : E → ℂ) (x : E) : ℝ := -2 * (F x).re

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem metricWeight_potential {ι : Type*} [Fintype ι] (ρ : ι → E → ℝ)
    (t : ι → E → ℂ) (x : E) :
    metricWeight (Weights.potential ρ t) x = -Real.log (Weights.metricSq ρ t x) := by
  rw [metricWeight, Weights.metricSq, Real.log_exp, neg_mul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem contDiffAt_metricWeight (hF : ContDiffAt ℝ n F p) :
    ContDiffAt ℝ n (metricWeight F) p :=
  contDiffAt_const.mul (reCLM.contDiff.contDiffAt.comp p hF)

/-- Normalized curvature of the local connection. -/
def theta (F : E → ℂ) (x : E) :=
  (2 * Real.pi)⁻¹ • extDeriv (eta F + etaBar F) x

/-- The antiholomorphic differential preserves every holomorphic factor.
This pointwise version needs only real differentiability of the quotient. -/
theorem dbar_mul {u : E → ℂ} (hu : DifferentiableAt ℂ u p)
    (hA : DifferentiableAt ℝ A p) (hF : F =ᶠ[𝓝 p] u * A) :
    dbar F p = u p • dbar A p := by
  apply ContinuousAlternatingMap.ext
  intro v
  change dbar F p v = u p * dbar A p v
  rw [dbar_apply, dbar_apply]
  have hr := hu.hasFDerivAt.restrictScalars ℝ
  unfold Weights.dbar
  rw [hF.fderiv_eq, fderiv_mul hr.differentiableAt hA, hr.fderiv]
  have he (y : E) : (fderiv ℂ u p).restrictScalars ℝ y = fderiv ℂ u p y := rfl
  simp only [add_apply, smul_apply, he, map_smul, smul_eq_mul]
  linear_combination (A p * fderiv ℂ u p (v 0) / 2) * Complex.I_sq

/-- Both summands retain the entire power, even at a singular point. -/
theorem eta_factor {q : ℕ} (hw : AnalyticAt ℂ w p)
    (hA : ContDiffAt ℝ 1 A p) (hF : ∀ᶠ z in 𝓝 p, F z = w z ^ q * A z) :
    eta F =ᶠ[𝓝 p] (w ^ q) • eta A ∧
      etaBar F =ᶠ[𝓝 p] ((conj ∘ w) ^ q) • etaBar A := by
  suffices h : ∀ᶠ z in 𝓝 p, eta F z = w z ^ q • eta A z ∧
      etaBar F z = conj (w z) ^ q • etaBar A z from
    ⟨h.mono (fun _ hx => hx.1), h.mono (fun _ hx => hx.2)⟩
  filter_upwards [(hw.pow q).eventually_analyticAt, hA.eventually (by simp),
    eventually_eventually_nhds.mpr hF] with z hz ha he
  have hd := dbar_mul (F := F) hz.differentiableAt (ha.differentiableAt one_ne_zero) he
  have h : eta F z = w z ^ q • eta A z := by
    rw [eta, hd, eta, smul_comm]
    rfl
  refine ⟨h, ?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  change etaBar F z v = conj (w z) ^ q * etaBar A z v
  rw [etaBar_apply, etaBar_apply, h]
  change conj (w z ^ q * eta A z v) = _
  rw [map_mul, map_pow]

theorem theta_eq_curvature {μ : ℕ} (hw : AnalyticAt ℂ w p)
    (hA : ContDiffAt ℝ 1 A p)
    (hF : ∀ᶠ z in 𝓝 p, F z = w z ^ (2 * μ + 1) * A z) :
    theta F p = Curvature.curvature μ w (eta A) (etaBar A) p := by
  obtain ⟨he, he'⟩ := eta_factor hw hA hF
  rw [theta, Curvature.curvature, (he.add he').extDeriv_eq]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem reduce_one (hA : ContDiffAt ℝ 2 A p) : ContDiffAt ℝ 1 A p :=
  hA.of_le (by norm_num)

theorem contDiffAt_of_factor {q : ℕ} (hw : AnalyticAt ℂ w p)
    (hA : ContDiffAt ℝ 2 A p) (hF : ∀ᶠ z in 𝓝 p, F z = w z ^ q * A z) :
    ContDiffAt ℝ 2 F p :=
  ((hw.pow q).restrictScalars.contDiffAt.mul hA).congr_of_eventuallyEq hF

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- To bound a monotone family of quantities uniformly on K, it suffices
to bound them on compact subsets admitting a single C² quotient. -/
private theorem local_bound {q : ℕ} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ∃ A : E → ℂ, ContDiffAt ℝ 2 A x ∧
      ∀ᶠ z in 𝓝 x, F z = w z ^ q * A z)
    (P : E → ℝ → Prop)
    (hmono : ∀ x, ∀ {C D}, C ≤ D → P x C → P x D)
    (hlocal : ∀ L ⊆ K, IsCompact L → ∀ A : E → ℂ,
      (∀ x ∈ L, ContDiffAt ℝ 2 A x) →
      (∀ x ∈ L, ∀ᶠ z in 𝓝 x, F z = w z ^ q * A z) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, P x C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, P x C := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, by simp⟩
  · rintro S T hST ⟨C, hC, h⟩
    exact ⟨C, hC, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨C, hC, h⟩ ⟨D, hD, k⟩
    refine ⟨max C D, hC.trans (le_max_left _ _), fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact hmono x (le_max_left _ _) (h x hx)
    · exact hmono x (le_max_right _ _) (k x hx)
  · intro x hx
    obtain ⟨A, ha, he⟩ := hF x hx
    obtain ⟨L, hL, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset
      ((ha.eventually (by simp)).and (eventually_eventually_nhds.mpr he))
    exact ⟨K ∩ L, inter_mem_nhdsWithin K hL,
      hlocal _ inter_subset_left (hK.inter_right hcl) A
        (fun _ hz => (hsub hz.2).1) (fun _ hz => (hsub hz.2).2)⟩

/-- The estimate |θ| ≤ C |w|^(2μ) up to and including the singular
set. Each point may use a different smooth quotient. -/
theorem curvature_bound (μ : ℕ) (hK : IsCompact K)
    (hw : ∀ x ∈ K, AnalyticAt ℂ w x)
    (hF : ∀ x ∈ K, ∃ A : E → ℂ, ContDiffAt ℝ 2 A x ∧
      ∀ᶠ z in 𝓝 x, F z = w z ^ (2 * μ + 1) * A z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖theta F x‖ ≤ C * ‖w x‖ ^ (2 * μ) := by
  refine local_bound hK hF (fun x C => ‖theta F x‖ ≤ C * ‖w x‖ ^ (2 * μ))
    (fun _ _ _ h h' => h'.trans (mul_le_mul_of_nonneg_right h (by positivity))) ?_
  intro L hl hL A hA he
  obtain ⟨C, hC, h⟩ := Curvature.curvature_bound (w := w) (β := eta A) (γ := etaBar A)
    μ hL (fun z hz => (hw z (hl hz)).restrictScalars.contDiffAt)
    (fun z hz => contDiffAt_eta (hA z hz)) (fun z hz => contDiffAt_etaBar (hA z hz))
  refine ⟨C, hC, fun z hz => ?_⟩
  rw [theta_eq_curvature (μ := μ) (hw z (hl hz)) (reduce_one (hA z hz)) (he z hz)]
  exact h z hz

/-- Both estimates of (4.11) on a compact set, for a potential admitting
pointwise local factorizations. The quotients need not agree on overlaps. -/
theorem band_bounds (μ : ℕ) (hK : IsCompact K)
    (hw : ∀ x ∈ K, AnalyticAt ℂ w x)
    (hF : ∀ x ∈ K, ∃ A : E → ℂ, ContDiffAt ℝ 2 A x ∧
      ∀ᶠ z in 𝓝 x, F z = w z ^ (2 * μ + 1) * A z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ∀ x ∈ K, w x ≠ 0 →
      x ∈ Mass.band (Curvature.weight w (metricWeight F)) s →
      ‖fderiv ℝ (Curvature.weight w (metricWeight F)) x‖ ^ 2 ≤ C * Real.exp s ∧
      ‖theta F x‖ ≤ C * Real.exp (-(μ : ℝ) * s) := by
  let ψ := Curvature.weight w (metricWeight F)
  obtain ⟨C, hC, h⟩ := local_bound hK hF
    (fun x B => ∀ s : ℝ, w x ≠ 0 → x ∈ Mass.band ψ s →
      ‖fderiv ℝ ψ x‖ ^ 2 ≤ B * Real.exp s ∧
      ‖theta F x‖ ≤ B * Real.exp (-(μ : ℝ) * s))
    (by
      intro x B D hBD hb s hn ht
      obtain ⟨hu, hv⟩ := hb s hn ht
      exact ⟨hu.trans (mul_le_mul_of_nonneg_right hBD (Real.exp_pos _).le),
        hv.trans (mul_le_mul_of_nonneg_right hBD (Real.exp_pos _).le)⟩)
    (by
      intro L hl hL A hA he
      have hs (z : E) (hz : z ∈ L) : ContDiffAt ℝ 1 (metricWeight F) z :=
        contDiffAt_metricWeight (reduce_one (contDiffAt_of_factor
          (hw z (hl hz)) (hA z hz) (he z hz)))
      obtain ⟨B, hB, hb⟩ := Curvature.band_bounds (w := w) (β := eta A) (γ := etaBar A)
        μ hL (fun z hz => (hw z (hl hz)).restrictScalars.contDiffAt) hs
        (fun z hz => contDiffAt_eta (hA z hz)) (fun z hz => contDiffAt_etaBar (hA z hz))
      refine ⟨B, hB, fun z hz s hn ht => ?_⟩
      rw [theta_eq_curvature (μ := μ) (hw z (hl hz)) (reduce_one (hA z hz)) (he z hz)]
      exact hb s z hz hn ht)
  exact ⟨C, hC, fun s x hx => h x hx s⟩

/-- We use the unnormalized convention dᶜa(v) = -da(iv)/2.
Its exterior derivative is i ∂∂̄a. -/
def dcUnnormalized (a : E → ℝ) (x : E) : OneForm E :=
  asForm (ofRealCLM.comp ((-1 / 2 : ℝ) • (fderiv ℝ a x).comp (J E)))

theorem dcUnnormalized_apply (a : E → ℝ) (x : E) (v : Fin 1 → E) :
    dcUnnormalized a x v = ((-1 / 2 * fderiv ℝ a x (I • v 0) : ℝ) : ℂ) := rfl

theorem contDiffAt_dcUnnormalized {a : E → ℝ} (ha : ContDiffAt ℝ (n + 1) a p) :
    ContDiffAt ℝ n (dcUnnormalized a) p :=
  (asForm (E := E)).contDiff.contDiffAt.comp p
    ((contDiffAt_const (c := ofRealCLM)).clm_comp
      (((ha.fderiv_right (m := n) le_rfl).clm_comp contDiffAt_const).const_smul (-1 / 2 : ℝ)))

/-- The metric curvature iΘ before the factor 1/(2π). -/
def iTheta (a : E → ℝ) := extDeriv (dcUnnormalized a)

/-- Normalization of ddᶜ in §4. -/
def ddc (a : E → ℝ) (x : E) := (2 * Real.pi)⁻¹ • iTheta a x

def phase (F : E → ℂ) (x : E) : ℂ := ((F x).im : ℂ)

def phaseForm (F : E → ℂ) (x : E) :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (phase F x)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem contDiffAt_phase (hF : ContDiffAt ℝ n F p) :
    ContDiffAt ℝ n (phase F) p :=
  ofRealCLM.contDiff.contDiffAt.comp p (imCLM.contDiff.contDiffAt.comp p hF)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem phaseForm_deriv (F : E → ℂ) (x : E) :
    extDeriv (phaseForm F) x = asForm (fderiv ℝ (phase F) x) :=
  extDeriv_constOfIsEmpty (𝕜 := ℝ) (phase F) x

/-- The real connection differs from the metric connection by d Im(F). -/
theorem eta_add_etaBar (hF : DifferentiableAt ℝ F p) :
    eta F p + etaBar F p = dcUnnormalized (metricWeight F) p + extDeriv (phaseForm F) p := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply,
    etaBar_apply, eta_apply, dcUnnormalized_apply, phaseForm_deriv]
  have ha : fderiv ℝ (metricWeight F) p = (-2 : ℝ) • reCLM.comp (fderiv ℝ F p) :=
    ((reCLM.hasFDerivAt.comp p hF.hasFDerivAt).const_mul (-2 : ℝ)).fderiv
  have hb : fderiv ℝ (phase F) p = ofRealCLM.comp (imCLM.comp (fderiv ℝ F p)) :=
    (ofRealCLM.hasFDerivAt.comp p (imCLM.hasFDerivAt.comp p hF.hasFDerivAt)).fderiv
  rw [ha, hb]
  change -I * Weights.dbar F p (v 0) + conj (-I * Weights.dbar F p (v 0)) =
    ((-1 / 2 * (-2 * (fderiv ℝ F p (I • v 0)).re) : ℝ) : ℂ) +
      ((fderiv ℝ F p (v 0)).im : ℂ)
  apply Complex.ext <;>
    norm_num [Weights.dbar, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

/-- Real exterior differentiation removes the phase exactly, giving
iΘ = d(η + conjugate η) for the metric defined by the real part of F. -/
theorem iTheta_eq_extDeriv (hF : ContDiffAt ℝ 2 F p) :
    iTheta (metricWeight F) p = extDeriv (eta F + etaBar F) p := by
  have he : eta F + etaBar F =ᶠ[𝓝 p] dcUnnormalized (metricWeight F) + extDeriv (phaseForm F) := by
    filter_upwards [(reduce_one hF).eventually (by simp)] with z hz
    exact eta_add_etaBar (hz.differentiableAt one_ne_zero)
  have h₀ : ContDiffAt ℝ 2 (phaseForm F) p :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).contDiff.contDiffAt.comp p
      (contDiffAt_phase hF)
  have h₁ : ContDiffAt ℝ 1 (extDeriv (phaseForm F)) p := by
    rw [show extDeriv (phaseForm F) = _ from funext (phaseForm_deriv F)]
    exact (asForm (E := E)).contDiff.contDiffAt.comp p
      ((contDiffAt_phase hF).fderiv_right (m := 1) (by norm_num))
  have hd : ContDiffAt ℝ 1 (dcUnnormalized (metricWeight F)) p :=
    contDiffAt_dcUnnormalized (contDiffAt_metricWeight hF)
  rw [he.extDeriv_eq, extDeriv_add (hd.differentiableAt one_ne_zero)
    (h₁.differentiableAt one_ne_zero), extDeriv_extDeriv_apply h₀ (by simp), add_zero]
  rfl

theorem theta_eq_ddc (hF : ContDiffAt ℝ 2 F p) :
    theta F p = ddc (metricWeight F) p := by
  rw [theta, ddc, iTheta_eq_extDeriv hF]

/-- The normalized metric curvature depends only on the germ of the weight. -/
theorem ddc_congr {a b : E → ℝ} (he : a =ᶠ[𝓝 p] b) : ddc a p = ddc b p := by
  have hd : dcUnnormalized a =ᶠ[𝓝 p] dcUnnormalized b := by
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    rw [dcUnnormalized, dcUnnormalized, Filter.EventuallyEq.fderiv_eq hz]
  rw [ddc, ddc, iTheta, iTheta, hd.extDeriv_eq]

/-- A holomorphic change of potential affects neither connection summand. -/
theorem eta_add_holomorphic {G : E → ℂ} (hF : DifferentiableAt ℝ F p)
    (hg : DifferentiableAt ℂ G p) :
    eta (F + G) p = eta F p ∧ etaBar (F + G) p = etaBar F p := by
  have h : eta (F + G) p = eta F p := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [eta_apply, eta_apply]
    congr 1
    have hr := hg.hasFDerivAt.restrictScalars ℝ
    unfold Weights.dbar
    rw [fderiv_add hF hr.differentiableAt, hr.fderiv]
    have he (u : E) : (fderiv ℂ G p).restrictScalars ℝ u = fderiv ℂ G p u := rfl
    simp only [add_apply, he, map_smul, smul_eq_mul]
    linear_combination (fderiv ℂ G p (v 0) / 2) * Complex.I_sq
  refine ⟨h, ?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  rw [etaBar_apply, etaBar_apply, h]

theorem theta_add_holomorphic {G : E → ℂ} (hF : ContDiffAt ℝ 1 F p)
    (hg : AnalyticAt ℂ G p) : theta (F + G) p = theta F p := by
  have he : eta (F + G) + etaBar (F + G) =ᶠ[𝓝 p] eta F + etaBar F := by
    filter_upwards [hF.eventually (by simp), hg.eventually_analyticAt] with z hz hgz
    obtain ⟨ha, hb⟩ := eta_add_holomorphic (hz.differentiableAt one_ne_zero)
      hgz.differentiableAt
    exact congrArg₂ (· + ·) ha hb
  rw [theta, theta, he.extDeriv_eq]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Divide by the value at the base point to use a logarithm near 1.
No assumption on the argument of w at the base point is needed. -/
theorem exists_log_weight (hw : AnalyticAt ℂ w p) (hp : w p ≠ 0) :
    ∃ G : E → ℂ, AnalyticAt ℂ G p ∧
      ∀ᶠ z in 𝓝 p, (G z).re = Real.log ‖w z‖ := by
  let u : E → ℂ := fun z => w z / w p
  have hu : AnalyticAt ℂ u p := hw.div analyticAt_const hp
  have hg : u p ∈ slitPlane := by
    dsimp [u]
    rw [div_self hp]
    exact one_mem_slitPlane
  refine ⟨fun z => Complex.log (w z / w p) + Complex.log (w p),
    ((analyticAt_clog hg).comp hu).add analyticAt_const, ?_⟩
  filter_upwards [hw.continuousAt.eventually_ne hp] with z hz
  rw [add_re, Complex.log_re, Complex.log_re, norm_div, Real.log_div
    (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hp), sub_add_cancel]

/-- The punctured-neighborhood identity θ = ddᶜψ in Lemma 4.1. -/
theorem theta_eq_ddc_weight (hw : AnalyticAt ℂ w p) (hp : w p ≠ 0)
    (hF : ContDiffAt ℝ 2 F p) :
    theta F p = ddc (Curvature.weight w (metricWeight F)) p := by
  obtain ⟨G, hg, he⟩ := exists_log_weight hw hp
  rw [← theta_add_holomorphic (reduce_one hF) hg,
    theta_eq_ddc (F := F + G) (hF.add hg.restrictScalars.contDiffAt)]
  apply ddc_congr
  filter_upwards [he] with z hz
  rw [metricWeight, Pi.add_apply, add_re, hz, Curvature.weight, metricWeight, Real.log_pow]
  push_cast
  ring

/-- Equality of connection forms and curvature in the same chart,
for normalized transition functions and a common partition of unity. -/
theorem potential_glue {ι : Type*} [Fintype ι] (ρ : ι → E → ℝ)
    (f g : ι → E → ℂ) (t : E → ℂ)
    (ht : AnalyticAt ℂ t p) (ht₁ : t p = 1) (hs : ∀ᶠ z in 𝓝 p, ∑ j, ρ j z = 1)
    (h : ∀ j, (∀ᶠ z in 𝓝 p, ρ j z = 0) ∨ (AnalyticAt ℂ (f j) p ∧ f j p = 1 ∧
      ∀ᶠ z in 𝓝 p, g j z = f j z * t z))
    (hf : ContDiffAt ℝ ∞ (Weights.potential ρ f) p) :
    eta (Weights.potential ρ g) =ᶠ[𝓝 p] eta (Weights.potential ρ f) ∧
      etaBar (Weights.potential ρ g) =ᶠ[𝓝 p] etaBar (Weights.potential ρ f) ∧
      theta (Weights.potential ρ g) =ᶠ[𝓝 p] theta (Weights.potential ρ f) := by
  have he : eta (Weights.potential ρ g) =ᶠ[𝓝 p] eta (Weights.potential ρ f) := by
    filter_upwards [Weights.dbar_glue ρ f g t ht ht₁ hs h hf] with z hz
    apply ContinuousAlternatingMap.ext
    intro v
    rw [eta_apply, eta_apply, hz]
  have hb : etaBar (Weights.potential ρ g) =ᶠ[𝓝 p] etaBar (Weights.potential ρ f) := by
    filter_upwards [he] with z hz
    apply ContinuousAlternatingMap.ext
    intro v
    rw [etaBar_apply, etaBar_apply, hz]
  refine ⟨he, hb, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr (he.add hb)] with z hz
  rw [theta, theta, Filter.EventuallyEq.extDeriv_eq hz]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The scalar logarithmic weight is the negative logarithm of the
squared norm of the section in the chosen frame. -/
theorem weight_potential {ι : Type*} [Fintype ι] (ρ : ι → E → ℝ)
    (t : ι → E → ℂ) (hp : w p ≠ 0) :
    Curvature.weight w (metricWeight (Weights.potential ρ t)) p =
      -Real.log (Weights.metricSq ρ t p * ‖w p‖ ^ 2) := by
  rw [Curvature.weight, metricWeight_potential, Real.log_mul (Weights.positive ρ t p).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))]
  ring

/-- Normalized dᶜa(v) = -da(iv)/(4π). -/
def dc (a : E → ℝ) : E → OneForm E := (2 * Real.pi)⁻¹ • dcUnnormalized a

theorem ddc_eq_extDeriv (a : E → ℝ) : ddc a = extDeriv (dc a) := by
  funext x
  rw [dc, extDeriv_smul]
  rfl

theorem contDiffAt_theta (hF : ContDiffAt ℝ (n + 1 + 1) F p) :
    ContDiffAt ℝ n (theta F) p := by
  have he : ContDiffAt ℝ (n + 1) (eta F + etaBar F) p :=
    (contDiffAt_eta hF).add (contDiffAt_etaBar hF)
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E ℂ
  exact (L.contDiff.contDiffAt.comp p
    (he.fderiv_right (m := n) le_rfl)).const_smul (2 * Real.pi)⁻¹

/-- The smooth curvature extends across the divisor, with no
nonvanishing assumption on the local equation or its derivative. -/
theorem smooth_theta (hF : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (theta F) p :=
  contDiffAt_theta (by simpa using hF)

theorem theta_closed (hF : ContDiffAt ℝ 3 F p) : extDeriv (theta F) p = 0 := by
  have he : ContDiffAt ℝ 2 (eta F + etaBar F) p :=
    (contDiffAt_eta hF).add (contDiffAt_etaBar hF)
  change extDeriv ((2 * Real.pi)⁻¹ • extDeriv (eta F + etaBar F)) p = 0
  rw [extDeriv_smul, extDeriv_extDeriv_apply he (by simp), smul_zero]

section Pullback

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {f : E → V} {G : V → ℂ}

/-- Directional antiholomorphic differentiation is natural under a
holomorphic coordinate change. -/
theorem dbar_comp (hf : DifferentiableAt ℂ f p) (hG : DifferentiableAt ℝ G (f p))
    (v : E) :
    Weights.dbar (G ∘ f) p v = Weights.dbar G (f p) (fderiv ℝ f p v) := by
  have hr := hf.hasFDerivAt.restrictScalars ℝ
  rw [Weights.dbar, Weights.dbar, fderiv_comp p hG hr.differentiableAt, hr.fderiv]
  have he (u : E) : (fderiv ℂ f p).restrictScalars ℝ u = fderiv ℂ f p u := rfl
  simp only [ContinuousLinearMap.comp_apply, he, map_smul]

theorem eta_pullback (hf : DifferentiableAt ℂ f p) (hG : DifferentiableAt ℝ G (f p)) :
    eta (G ∘ f) p = (eta G (f p)).compContinuousLinearMap (fderiv ℝ f p) ∧
    etaBar (G ∘ f) p = (etaBar G (f p)).compContinuousLinearMap (fderiv ℝ f p) := by
  constructor
  · apply ContinuousAlternatingMap.ext
    intro v
    change eta (G ∘ f) p v = eta G (f p) (fderiv ℝ f p ∘ v)
    rw [eta_apply, eta_apply, dbar_comp hf hG, Function.comp_apply]
  · apply ContinuousAlternatingMap.ext
    intro v
    change etaBar (G ∘ f) p v = etaBar G (f p) (fderiv ℝ f p ∘ v)
    rw [etaBar_apply, etaBar_apply, eta_apply, eta_apply, dbar_comp hf hG, Function.comp_apply]

/-- Curvature commutes with holomorphic pullback, including across the
divisor. The coordinate change need not be locally invertible. -/
theorem theta_pullback [CompleteSpace V] (hf : AnalyticAt ℂ f p) (hG : ContDiffAt ℝ 2 G (f p)) :
    theta (G ∘ f) p = (theta G (f p)).compContinuousLinearMap (fderiv ℝ f p) := by
  have he : eta (G ∘ f) + etaBar (G ∘ f) =ᶠ[𝓝 p]
      fun z => ((eta G + etaBar G) (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
    have h : ∀ᶠ z in 𝓝 (f p), ContDiffAt ℝ 2 G z := hG.eventually (by simp)
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually h] with z hz hgz
    obtain ⟨ha, hb⟩ := eta_pullback hz.differentiableAt (hgz.differentiableAt (by norm_num))
    rw [Pi.add_apply, ha, hb]
    rfl
  have hd : ContDiffAt ℝ 1 (eta G + etaBar G) (f p) :=
    (contDiffAt_eta hG).add (contDiffAt_etaBar hG)
  have hf' : ContDiffAt ℝ 2 f p := hf.restrictScalars.contDiffAt
  rw [theta, theta, he.extDeriv_eq, extDeriv_pullback
    (hd.differentiableAt one_ne_zero) hf' (by simp)]
  rfl

/-- The normalized operator on real functions transforms as a 2-form
under holomorphic changes of coordinates. -/
theorem ddc_pullback [CompleteSpace V] {a : V → ℝ}
    (hf : AnalyticAt ℂ f p) (ha : ContDiffAt ℝ 2 a (f p)) :
    ddc (a ∘ f) p = (ddc a (f p)).compContinuousLinearMap (fderiv ℝ f p) := by
  let H : V → ℂ := fun z => ((-1 / 2 * a z : ℝ) : ℂ)
  have hH : ContDiffAt ℝ 2 H (f p) :=
    ofRealCLM.contDiff.contDiffAt.comp (f p) (contDiffAt_const.mul ha)
  have he : metricWeight H = a := by
    funext z
    simp [metricWeight, H]
    ring
  have he' : metricWeight (H ∘ f) = a ∘ f := congrArg (· ∘ f) he
  have h := theta_pullback hf hH
  rw [theta_eq_ddc (hH.comp p hf.restrictScalars.contDiffAt), theta_eq_ddc hH,
    he', he] at h
  exact h

end Pullback

end DivisorNeighborhoods.Connection
