module

public import Bridges.TraceGTProblemV7

/-!
# Smoothness from square-integrable distributional derivatives

An order-two Bessel potential gains two Sobolev orders by the Laplacian
identity for tempered distributions. Iterate this step, then use the ANNS
smooth representative theorem for the resulting family of bounds.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory TemperedDistribution ANNS.EllipticLocal
open scoped Topology ContDiff LineDeriv Laplacian Real SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ}
local notation "L₂" => Lp ℂ 2 (volume : Measure (Euclidean n))

private theorem bessel_two (f : 𝓢'(Euclidean n, ℂ)) :
    besselPotential (Euclidean n) ℂ 2 f = f - (Complex.ofReal ((2 * π)^2))⁻¹ • Δ f := by
  let a : Bool → Euclidean n → ℂ :=
    fun i x => if i then 1 else Complex.ofReal (‖x‖ ^ 2)
  have h (i : Bool) (_ : i ∈ Finset.univ) : Function.HasTemperateGrowth (a i) := by
    cases i <;> simp only [a,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hmul := fourierMultiplierCLM_sum ℂ h
  simp only [Fintype.sum_bool,a,Bool.false_eq_true,↓reduceIte] at hmul
  have hne : Complex.ofReal ((2 * π)^2) ≠ 0 := by
    exact_mod_cast (show (2 * π)^2 ≠ 0 by positivity)
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,← Complex.coe_smul,
    Complex.ofReal_neg,smul_smul,mul_neg,inv_mul_cancel₀ hne,neg_smul,one_smul,
    sub_neg_eq_add,besselPotential]
  simp only [div_self (by norm_num : (2:ℝ) ≠ 0),Real.rpow_one,Complex.ofReal_add,
    Complex.ofReal_one,hmul,fourierMultiplierCLM_const,one_smul,
    add_apply,ContinuousLinearMap.id_apply]

private theorem euclidean_basis (i : Fin n) :
    EuclideanSpace.basisFun (Fin n) ℝ i = directions n i := by
  rw [EuclideanSpace.basisFun_apply,directions,Pi.basisFun_apply]
  rfl

private theorem sobolev_sum {s : ℝ} (a : Fin n → 𝓢'(Euclidean n, ℂ))
    (ha : ∀ i, MemSobolev s 2 (a i)) (t : Finset (Fin n)) :
    MemSobolev s 2 (∑ i ∈ t, a i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

/-- A family of L² distributions closed under every coordinate derivative
has smooth representatives. In the application the family consists of
the weak derivatives of a compactly supported extension. -/
theorem smooth_tempered (P : L₂ → Prop)
    (hd : ∀ f, P f → ∀ j : Fin n, ∃ d, P d ∧
      ∂_{directions n j} (Lp.toTemperedDistribution f) = Lp.toTemperedDistribution d)
    {f : L₂} (hf : P f) :
    ∃ F : Euclidean n → ℂ, ContDiff ℝ ∞ F ∧ F =ᵐ[volume] f := by
  have h (k : ℕ) : ∀ v, P v → MemSobolev (2 * (k:ℝ)) 2 (Lp.toTemperedDistribution v) := by
    induction k with
    | zero =>
      intro v _
      rw [Nat.cast_zero,mul_zero,memSobolev_zero_iff]
      exact ⟨v,rfl⟩
    | succ k ih =>
      intro v hv
      have hΔ : MemSobolev (2 * (k:ℝ)) 2 (Δ (Lp.toTemperedDistribution v)) := by
        rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
        apply sobolev_sum
        intro j
        obtain ⟨d,h₁,e₁⟩ := hd v hv j
        obtain ⟨b,h₂,e₂⟩ := hd d h₁ j
        rw [euclidean_basis j,e₁,e₂]
        exact ih b h₂
      rw [Nat.cast_succ,show (2:ℝ) * (k + 1 : ℝ) = 2 + 2 * (k:ℝ) by ring,
        ← memSobolev_besselPotential_iff,bessel_two]
      exact (ih v hv).sub (hΔ.smul _)
  obtain ⟨F,hF,he⟩ := ANNS.FourierRegularity.lp_all_sobolev_smooth_representative f
    (fun k => (h k f hf).mono (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact ⟨F,hF,he⟩

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
