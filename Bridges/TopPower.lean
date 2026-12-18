module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity

/-!
# Powers of a sum of commuting square-zero elements

For ω = ∑ eᵢ with eᵢ = dxᵢ ∧ dyᵢ, write Ωₖ = ωᵏ / k!.
If x already annihilates all but k+1 possible indices, then
x ∧ Ωₖ₊₁ = x ∧ eᵢ ∧ Ωₖ for *each* remaining index i.
This also proves the vanishing of products with repeated directions.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Exterior

variable {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]

def divided (ω : A) (k : ℕ) := ((k.factorial : ℂ)⁻¹) • ω ^ k

theorem scaled_divided (ω : A) (k : ℕ) :
    (k.factorial : ℂ) • divided ω k = ω ^ k := by
  exact smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero k) _

theorem divided_step (ω : A) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) • divided ω (k+1) = ω * divided ω k := by
  have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [divided, divided, Nat.factorial_succ, Nat.cast_mul, smul_smul,
    mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hk, mul_one, pow_succ', mul_smul_comm]

structure Blocks (e : ι → A) : Prop where
  sq : ∀ i, e i * e i = 0
  commute : ∀ i j, Commute (e i) (e j)

namespace Blocks

variable {e : ι → A} (h : Blocks e)

omit [Algebra ℂ A] [Fintype ι] in
include h in
private theorem remove {x : A} {s : Finset ι} (hx : ∀ j ∉ s, x * e j = 0) (i : ι) :
    ∀ j ∉ s.erase i, x * e i * e j = 0 := by
  intro j hj
  by_cases hij : j = i
  · subst j
    rw [mul_assoc, h.sq, mul_zero]
  have hj' := fun hjs => hj (Finset.mem_erase.mpr ⟨hij, hjs⟩)
  rw [mul_assoc, (h.commute i j).eq, ← mul_assoc, hx j hj', zero_mul]

include h in
/-- Mark one of the remaining factors. The normalization cancels the
number of choices for the first factor in the power expansion. -/
theorem mark {k : ℕ} {x : A} {s : Finset ι} (hs : s.card = k+1)
    (hx : ∀ j ∉ s, x * e j = 0) {i : ι} (hi : i ∈ s) :
    x * divided (∑ j, e j) (k+1) = x * e i * divided (∑ j, e j) k := by
  induction k generalizing x s i with
  | zero =>
    have he : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
      by_contra hji
      have hh := Finset.one_lt_card.mpr ⟨j,hj,i,hi,hji⟩
      omega⟩
    change x * divided (∑ j, e j) 1 = _
    simp only [divided, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, pow_one, pow_zero, mul_one, Finset.mul_sum]
    rw [Finset.sum_eq_single i (fun j _ hj => hx j (by simpa [he] using hj))
      (by simp)]
  | succ k ih =>
    let ω := ∑ j, e j
    have same : ∀ j ∈ s, x * e j * divided ω (k+1) = x * e i * divided ω (k+1) := by
      intro j hj
      by_cases hji : j = i
      · subst j; rfl
      have hj' := Finset.mem_erase.mpr ⟨hji, hj⟩
      have hi' := Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩
      rw [ih (by rw [Finset.card_erase_of_mem hj,hs]; omega) (h.remove hx j) hi',
          ih (by rw [Finset.card_erase_of_mem hi,hs]; omega) (h.remove hx i) hj',
          mul_assoc x (e j), (h.commute j i).eq, ← mul_assoc x]
    apply smul_right_injective (R := ℂ) (M := A) (show (↑s.card : ℂ) ≠ 0 by rw [hs]; exact_mod_cast Nat.succ_ne_zero (k+1))
    dsimp only
    conv_lhs => rw [hs, ← mul_smul_comm, divided_step, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_subset (f := fun j => x * e j * divided ω (k+1)) (Finset.subset_univ s) (by
      intro j _ hj
      rw [hx j hj,zero_mul]), Finset.sum_congr rfl same, Finset.sum_const, Nat.cast_smul_eq_nsmul]

end Blocks

end DivisorNeighborhoods.Exterior
