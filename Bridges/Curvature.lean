module

public import DivisorNeighborhoods.MassIntegrals
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The local curvature estimate in Lemma 4.1

All derivatives are real derivatives, even for a complex-valued defining
function. No division by w is used. The estimate is valid on the zero set
as well, including singular points and repeated local factors.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace DivisorNeighborhoods.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {w : E → ℂ}

abbrev OneForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 1]→L[ℝ] ℂ

/-- The derivative loses at most one power of a local equation. -/
theorem derivative_bound {β : E → OneForm E} {x : E} (k : ℕ)
    (hw : DifferentiableAt ℝ w x) (hb : DifferentiableAt ℝ β x) :
    ‖extDeriv ((w ^ (k + 1)) • β) x‖ ≤
      (2 * (‖w x‖ * ‖fderiv ℝ β x‖ +
        (k + 1 : ℝ) * ‖fderiv ℝ w x‖ * ‖β x‖)) * ‖w x‖ ^ k := by
  let L := fderiv ℝ (w ^ (k + 1)) x
  have hL : ‖L.smulRight (β x)‖ ≤ ‖L‖ * ‖β x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm ‖L‖]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm y) (norm_nonneg _)
  have hn := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le
    (fderiv ℝ (w ^ (k + 1) • β) x)
  refine hn.trans ?_
  rw [fderiv_smul (hw.pow _) hb]
  have hm := (norm_add_le ((w ^ (k + 1)) x • fderiv ℝ β x)
    (L.smulRight (β x))).trans (add_le_add le_rfl hL)
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ ((1 : ℕ) : ℝ) + 1 by positivity)).trans ?_
  have hdl : ‖L‖ ≤ ((k + 1 : ℝ) * ‖w x‖ ^ k) * ‖fderiv ℝ w x‖ := by
    dsimp only [L]
    rw [fderiv_pow _ hw, nsmul_eq_mul, Nat.add_sub_cancel]
    refine (norm_smul_le (((k+1 : ℕ) : ℂ) * w x ^ k) (fderiv ℝ w x)).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hfirst : ‖(w ^ (k + 1)) x • fderiv ℝ β x‖ ≤
      ‖(w ^ (k + 1)) x‖ * ‖fderiv ℝ β x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    rw [smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ β x).le_opNorm y) (norm_nonneg _)
  have hterm := add_le_add hfirst
    (mul_le_mul_of_nonneg_right hdl (norm_nonneg (β x)))
  refine (mul_le_mul_of_nonneg_left hterm (show 0 ≤ ((1 : ℕ) : ℝ) + 1 by positivity)).trans ?_
  rw [Pi.pow_apply, norm_pow]
  push_cast
  rw [pow_succ]
  exact le_of_eq (by ring)

/-- Compactness gives a single constant for the entire chart piece. -/
theorem compact_bound {β : E → OneForm E} (k : ℕ) (hK : IsCompact K)
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x) (hb : ∀ x ∈ K, ContDiffAt ℝ 1 β x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖extDeriv (w ^ (k + 1) • β) x‖ ≤ C * ‖w x‖ ^ k := by
  let F : E → ℝ := fun x => 2 * (‖w x‖ * ‖fderiv ℝ β x‖ +
    (k + 1 : ℝ) * ‖fderiv ℝ w x‖ * ‖β x‖)
  have hc : ContinuousOn F K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul (((hw x hx).continuousAt.norm.mul
      ((hb x hx).continuousAt_fderiv one_ne_zero).norm).add
      ((continuousAt_const.mul ((hw x hx).continuousAt_fderiv one_ne_zero).norm).mul
        (hb x hx).continuousAt.norm))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 0 C, le_max_left _ _, fun x hx => ?_⟩
  exact (derivative_bound k ((hw x hx).differentiableAt one_ne_zero)
    ((hb x hx).differentiableAt one_ne_zero)).trans
    (mul_le_mul_of_nonneg_right (((le_abs_self (F x)).trans
      (hC x hx)).trans (le_max_right _ _)) (by positivity))

/-- In the formula d(η + η̄), the second smooth coefficient γ is the
conjugate of β. Allowing an independent coefficient costs nothing. -/
def curvature (μ : ℕ) (w : E → ℂ) (β γ : E → OneForm E) (x : E) :=
  (2 * Real.pi)⁻¹ • extDeriv
    ((w ^ (2 * μ + 1)) • β + ((conj ∘ w) ^ (2 * μ + 1)) • γ) x

theorem curvature_bound {β γ : E → OneForm E} (μ : ℕ) (hK : IsCompact K)
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ 1 β x) (hg : ∀ x ∈ K, ContDiffAt ℝ 1 γ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖curvature μ w β γ x‖ ≤ C * ‖w x‖ ^ (2 * μ) := by
  have hw' : ∀ x ∈ K, ContDiffAt ℝ 1 (conj ∘ w) x :=
    fun x hx => Complex.conjCLE.contDiff.contDiffAt.comp x (hw x hx)
  obtain ⟨B, hB, h₁⟩ := compact_bound (2 * μ) hK hw hb
  obtain ⟨G, hG, h₂⟩ := compact_bound (2 * μ) hK hw' hg
  refine ⟨‖(2 * Real.pi)⁻¹‖ * (B + G), by positivity, fun x hx => ?_⟩
  rw [curvature, extDeriv_add (((hw x hx).differentiableAt one_ne_zero).pow _ |>.smul
    ((hb x hx).differentiableAt one_ne_zero))
    (((hw' x hx).differentiableAt one_ne_zero).pow _ |>.smul
    ((hg x hx).differentiableAt one_ne_zero)), norm_smul, mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply add_le_add (h₁ x hx)
  simpa only [Function.comp_apply, Complex.norm_conj] using h₂ x hx

/-- Logarithmic weight in a local frame, away from the divisor. -/
def weight (w : E → ℂ) (a : E → ℝ) (x : E) : ℝ := a x - Real.log (‖w x‖ ^ 2)

/-- The estimate is multiplied by |w| to expose the cancellation.
The differential of w is allowed to vanish. -/
theorem weight_derivative {a : E → ℝ} {x : E} (hw : DifferentiableAt ℝ w x)
    (ha : DifferentiableAt ℝ a x) (hx : w x ≠ 0) :
    ‖fderiv ℝ (weight w a) x‖ * ‖w x‖ ≤
      ‖fderiv ℝ a x‖ * ‖w x‖ + 2 * ‖fderiv ℝ w x‖ := by
  let f := fun z : ℂ => ‖z‖
  have hf : DifferentiableAt ℝ f (w x) := (differentiableAt_id.norm ℝ hx)
  have hne : (f ∘ w) x ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hf.comp x hw).log hne
  have he : weight w a = a - (fun z => (2 : ℝ) * Real.log ((f ∘ w) z)) := by
    ext z
    simp [weight, f, Real.log_pow]
  rw [he, fderiv_sub ha (h.const_mul 2), fderiv_const_mul h, fderiv.log (hf.comp x hw) hne,
    fderiv_comp x hf hw]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [add_mul, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    norm_inv, show ‖(f ∘ w) x‖ = ‖w x‖ from Real.norm_of_nonneg (norm_nonneg _)]
  apply add_le_add le_rfl
  have hc := (fderiv ℝ f (w x)).opNorm_comp_le (fderiv ℝ w x)
  rw [norm_fderiv_norm hf, one_mul] at hc
  calc
    _ = 2 * ‖(fderiv ℝ f (w x)).comp (fderiv ℝ w x)‖ := by
      field_simp [norm_ne_zero_iff.mpr hx]
    _ ≤ _ := by gcongr

theorem weight_bound {a : E → ℝ} (hK : IsCompact K)
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x) (ha : ∀ x ∈ K, ContDiffAt ℝ 1 a x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, w x ≠ 0 →
      ‖fderiv ℝ (weight w a) x‖ ^ 2 ≤ C * (‖w x‖ ^ 2)⁻¹ := by
  let F := fun x => ‖fderiv ℝ a x‖ * ‖w x‖ + 2 * ‖fderiv ℝ w x‖
  have hc : ContinuousOn F K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact (((ha x hx).continuousAt_fderiv one_ne_zero).norm.mul
      (hw x hx).continuousAt.norm).add (continuousAt_const.mul
        ((hw x hx).continuousAt_fderiv one_ne_zero).norm)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C ^ 2, sq_nonneg _, fun x hx hne => ?_⟩
  have hh := (weight_derivative ((hw x hx).differentiableAt one_ne_zero)
    ((ha x hx).differentiableAt one_ne_zero) hne).trans ((le_abs_self (F x)).trans (hC x hx))
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hne) 2), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh _

/-- Both derivative estimates in (4.11), uniformly on every band in a
fixed compact piece. The defining function may have multiple factors. -/
theorem band_bounds {a : E → ℝ} {β γ : E → OneForm E} (μ : ℕ) (hK : IsCompact K)
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x) (ha : ∀ x ∈ K, ContDiffAt ℝ 1 a x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ 1 β x) (hg : ∀ x ∈ K, ContDiffAt ℝ 1 γ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ∀ x ∈ K, w x ≠ 0 → x ∈ Mass.band (weight w a) s →
      ‖fderiv ℝ (weight w a) x‖ ^ 2 ≤ C * Real.exp s ∧
      ‖curvature μ w β γ x‖ ≤ C * Real.exp (-(μ : ℝ) * s) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn a K from fun x hx => (ha x hx).continuousAt.continuousWithinAt)
  obtain ⟨P, hP, hd⟩ := weight_bound hK hw ha
  obtain ⟨Q, hQ, hθ⟩ := curvature_bound μ hK hw hb hg
  refine ⟨max (P * Real.exp (B + 3)) (Q * Real.exp (μ * (B + 3))), by positivity, ?_⟩
  intro s x hx hn ht
  have hb' := hB x hx
  rw [Real.norm_eq_abs, abs_le] at hb'
  change |a x - Real.log (‖w x‖ ^ 2) - s| ≤ 3 at ht
  rw [abs_le] at ht
  have hlog := Real.exp_log (pow_pos (norm_pos_iff.mpr hn) 2)
  constructor
  · refine (hd x hx hn).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.exp_pos s).le))
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hP
    calc
      _ = Real.exp (-Real.log (‖w x‖ ^ 2)) := by rw [Real.exp_neg, hlog]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · refine (hθ x hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.exp_pos _).le))
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hQ
    calc
      _ = Real.exp ((μ : ℝ) * Real.log (‖w x‖ ^ 2)) := by
        rw [Real.exp_natCast_mul, hlog, pow_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

end DivisorNeighborhoods.Curvature
