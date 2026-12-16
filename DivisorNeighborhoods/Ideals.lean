module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite-order comparison of divisor ideals (v7, Lemma 4.1)

At a stalk, let `I i` be the ideal of the i-th local component. The reduced
divisor has ideal `∏ i ∈ s, I i` and the divisor with multiplicities `a` has
ideal `∏ i ∈ s, I i ^ a i`. We prove the two inclusions of (4.6) for these
products in any commutative ring. No coprimality of the factors is needed.

We also check that the equations for a generating section in local frames
descend along the resulting quotient homomorphism, preserving its reduction.
The analytic identification of the local ideals with these products and the
construction of a Hermitian metric are separate geometric steps.
-/

@[expose] public section

namespace DivisorNeighborhoods.Ideals

variable {R ι : Type*} [CommRing R]

/-- v7, (4.6). A bound on multiplicities controls both inclusions of ideals. -/
theorem cofinal_powers (s : Finset ι) (I : ι → Ideal R) (a : ι → ℕ) (mMax q : ℕ)
    (ha : ∀ i ∈ s, 1 ≤ a i ∧ a i ≤ mMax) :
    (∏ i ∈ s, I i) ^ (mMax * q) ≤ (∏ i ∈ s, I i ^ a i) ^ q ∧
    (∏ i ∈ s, I i ^ a i) ^ q ≤ (∏ i ∈ s, I i) ^ q := by
  rw [pow_mul, ← Finset.prod_pow]
  constructor
  · apply Ideal.pow_right_mono
    exact Finset.prod_le_prod fun i hi => Ideal.pow_le_pow_right (ha i hi).2
  · apply Ideal.pow_right_mono
    exact Finset.prod_le_prod fun i hi => Ideal.pow_le_self (Nat.ne_of_gt (ha i hi).1)

/-- In the notation of v7, `Y_m` uses the power `m + 1` of the reduced ideal. -/
def orderFor (mMax μ : ℕ) : ℕ := mMax * (2 * μ + 1) - 1

theorem orderFor_succ (mMax μ : ℕ) (hm : 0 < mMax) :
    orderFor mMax μ + 1 = mMax * (2 * μ + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos _))

/-- The specific finite order used in v7, Lemma 4.1, with `q = 2μ + 1`. -/
theorem finite_order_powers (s : Finset ι) (I : ι → Ideal R) (a : ι → ℕ) (mMax μ : ℕ)
    (ha : ∀ i ∈ s, 1 ≤ a i ∧ a i ≤ mMax) (hm : 0 < mMax) :
    (∏ i ∈ s, I i) ^ (orderFor mMax μ + 1) ≤ (∏ i ∈ s, I i ^ a i) ^ (2 * μ + 1) ∧
    (∏ i ∈ s, I i ^ a i) ^ (2 * μ + 1) ≤ (∏ i ∈ s, I i) ^ (2 * μ + 1) := by
  rw [orderFor_succ mMax μ hm]
  exact cofinal_powers s I a mMax _ ha

section Restriction

variable {κ : Type*}

/-- Local equations at a stalk for the coordinates of a generating section.
The index ranges over the frames at the point and `g i j` changes coordinates
from frame `j` to frame `i`. -/
def Trivializes (J : Ideal R) (g : κ → κ → R) (u : κ → R ⧸ J) : Prop :=
  (∀ i, IsUnit (u i)) ∧ ∀ i j, u i = Ideal.Quotient.mk J (g i j) * u j

/-- Quotienting further preserves both invertibility and the gluing equations. -/
theorem Trivializes.restrict {J K : Ideal R} {g : κ → κ → R} {u : κ → R ⧸ J}
    (hu : Trivializes J g u) (h : J ≤ K) :
    Trivializes K g (fun i => Ideal.Quotient.factor h (u i)) := by
  refine ⟨fun i => (hu.1 i).map (Ideal.Quotient.factor h), fun i j => ?_⟩
  dsimp only
  rw [hu.2 i j, map_mul, Ideal.Quotient.factor_mk]

/-- The new coordinates have the same prescribed reduction modulo `L`.
This is the compatibility with `τ₀` used when passing to the ideal of `qD`. -/
theorem restrict_trivialization {J K L : Ideal R} (h : J ≤ K) (hk : K ≤ L)
    {g : κ → κ → R} {u : κ → R ⧸ J} {u₀ : κ → R ⧸ L}
    (hu : Trivializes J g u) (h₀ : ∀ i, Ideal.Quotient.factor (h.trans hk) (u i) = u₀ i) :
    ∃ v : κ → R ⧸ K, Trivializes K g v ∧ ∀ i, Ideal.Quotient.factor hk (v i) = u₀ i := by
  refine ⟨fun i => Ideal.Quotient.factor h (u i), hu.restrict h, fun i => ?_⟩
  rw [Ideal.Quotient.factor_comp_apply, h₀]

/-- At the order chosen in Lemma 4.1, restrict the coordinates of a generator
on `Y_m` to the quotient by `I_D^(2μ+1)`, keeping the fixed generator on `Y`. -/
theorem restrict_at_order (s : Finset ι) (I : ι → Ideal R) (a : ι → ℕ) (mMax μ : ℕ)
    (ha : ∀ i ∈ s, 1 ≤ a i ∧ a i ≤ mMax) (hm : 0 < mMax)
    {g : κ → κ → R} {u₀ : κ → R ⧸ (∏ i ∈ s, I i)}
    {u : κ → R ⧸ ((∏ i ∈ s, I i) ^ (orderFor mMax μ + 1))}
    (hu : Trivializes _ g u)
    (h₀ : ∀ i, Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero _)) (u i) = u₀ i) :
    ∃ v : κ → R ⧸ ((∏ i ∈ s, I i ^ a i) ^ (2 * μ + 1)), Trivializes _ g v ∧
      ∀ i, Ideal.Quotient.factor
        ((finite_order_powers s I a mMax μ ha hm).2.trans
          (Ideal.pow_le_self (Nat.succ_ne_zero _))) (v i) = u₀ i := by
  obtain ⟨hJK, hKL⟩ := finite_order_powers s I a mMax μ ha hm
  exact restrict_trivialization hJK (hKL.trans (Ideal.pow_le_self (Nat.succ_ne_zero _))) hu h₀

end Restriction

end DivisorNeighborhoods.Ideals
