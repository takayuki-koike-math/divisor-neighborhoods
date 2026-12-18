module

public import Bridges.TopPower
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Diagonal and mixed coefficients in a complex coframe

The coframe is split into rows i dzᵢ/2 and columns d z̄ⱼ. In particular
the axes multiply to the elementary summands of the Kähler form. Entries
of M are transposed because the ANNS Hermitian convention is linear in
the first variable. No positivity or diagonalization of M is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Exterior
open Finset

variable {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]

structure Cells (ι A : Type*) [Ring A] where
  row : ι → A
  col : ι → A
  rr : ∀ i j, row i * row j = -(row j * row i)
  rc : ∀ i j, row i * col j = -(col j * row i)
  cc : ∀ i j, col i * col j = -(col j * col i)
  rr_zero : ∀ i, row i * row i = 0
  cc_zero : ∀ i, col i * col i = 0

namespace Cells
variable (c : Cells ι A)

def entry (i j : ι) := c.row i * c.col j
def block (i : ι) := c.entry i i
def omega := ∑ i, c.block i
def form (M : Matrix ι ι ℂ) : A := ∑ i, ∑ j, M j i • c.entry i j
def diag (a : ι → ℂ) : A := ∑ i, a i • c.block i

omit [Fintype ι] [DecidableEq ι] [Algebra ℂ A] in
theorem entry_row (i j k : ι) : Commute (c.entry i j) (c.row k) := by
  change c.row i * c.col j * c.row k = c.row k * (c.row i * c.col j)
  rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr (c.rc k j), mul_neg, ← mul_assoc, c.rr, neg_mul, neg_neg,
    mul_assoc]

omit [Fintype ι] [DecidableEq ι] [Algebra ℂ A] in
theorem entry_col (i j k : ι) : Commute (c.entry i j) (c.col k) := by
  change c.row i * c.col j * c.col k = c.col k * (c.row i * c.col j)
  rw [mul_assoc, c.cc, mul_neg, ← mul_assoc, c.rc, neg_mul, neg_neg, mul_assoc]

omit [Fintype ι] [DecidableEq ι] [Algebra ℂ A] in
theorem row_zero (i j : ι) : c.entry i j * c.row i = 0 := by
  rw [(c.entry_row i j i).eq, entry, ← mul_assoc, c.rr_zero, zero_mul]

omit [Fintype ι] [DecidableEq ι] [Algebra ℂ A] in
theorem col_zero (i j : ι) : c.entry i j * c.col j = 0 := by
  rw [entry, mul_assoc, c.cc_zero, mul_zero]

omit [Fintype ι] [DecidableEq ι] [Algebra ℂ A] in
theorem blocks : Blocks c.block where
  sq i := by
    change c.entry i i * (c.row i * c.col i) = 0
    rw [← mul_assoc, c.row_zero, zero_mul]
  commute i j := (c.entry_row i i j).mul_right (c.entry_col i i j)

omit [Algebra ℂ A] [Fintype ι] [DecidableEq ι] in
theorem slot_commute (i j k : ι) : Commute (c.entry i j) (c.block k) :=
  (c.entry_row i j k).mul_right (c.entry_col i j k)

omit [DecidableEq ι] in
theorem diag_commute (a : ι → ℂ) (M : Matrix ι ι ℂ) : Commute (c.diag a) (c.form M) := by
  unfold diag form
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    Commute.sum_right _ _ _ fun k _ => ((c.slot_commute j k i).symm.smul_left _).smul_right _

theorem form_diagonal (a : ι → ℂ) : c.form (Matrix.diagonal a) = c.diag a := by
  simp [form, diag, Matrix.diagonal_apply, ite_smul, block]

theorem form_one : c.form 1 = c.omega := by
  rw [← Matrix.diagonal_one, c.form_diagonal]
  simp [diag, omega]

private theorem off {i j : ι} {x : A} {s : Finset ι} {k : ℕ}
    (hs : s.card = k + 1) (hx : ∀ l ∉ s, x * c.row l = 0 ∧ x * c.col l = 0)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    x * c.entry i j * divided c.omega k = 0 := by
  have hk := one_lt_card.mpr ⟨i,hi,j,hj,hne⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  have hs' : (s.erase i).card = m+1 := by rw [card_erase_of_mem hi,hs]; omega
  have he : ∀ l ∉ s.erase i, x * c.entry i j * c.block l = 0 := by
    intro l hl
    by_cases h : l = i
    · subst l
      change x * c.entry i j * (c.row i * c.col i) = 0
      rw [mul_assoc, ← mul_assoc (c.entry i j), c.row_zero, zero_mul, mul_zero]
    have h' := (hx l (fun hh => hl (mem_erase.mpr ⟨h,hh⟩))).1
    rw [mul_assoc, (c.slot_commute _ _ _).eq, ← mul_assoc]
    change x * (c.row l * c.col l) * c.entry i j = 0
    rw [← mul_assoc,h',zero_mul,zero_mul]
  rw [omega, c.blocks.mark hs' he (mem_erase.mpr ⟨Ne.symm hne,hj⟩)]
  have hz : c.entry i j * c.block j = 0 := by
    rw [(c.slot_commute _ _ _).eq]
    change c.row j * c.col j * c.entry i j = 0
    rw [mul_assoc, ← (c.entry_col i j j).eq, c.col_zero, mul_zero]
  rw [mul_assoc x, hz, mul_zero, zero_mul]

/-- Trace after excluding directions already used by x. -/
theorem partial_trace {x : A} {s : Finset ι} {k : ℕ}
    (hs : s.card = k + 1) (hx : ∀ l ∉ s, x * c.row l = 0 ∧ x * c.col l = 0)
    (M : Matrix ι ι ℂ) :
    x * c.form M * divided c.omega k =
      (∑ i ∈ s, M i i) • (x * divided c.omega (k+1)) := by
  have hz : ∀ i ∉ s, x * c.block i = 0 := by
    intro i hi
    rw [block, entry, ← mul_assoc, (hx i hi).1, zero_mul]
  simp only [form, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, sum_smul]
  have hzero (i j : ι) (hij : i ≠ j ∨ i ∉ s) : x * c.entry i j * divided c.omega k = 0 := by
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · exact c.off hs hx hi hj (hij.resolve_right (not_not.mpr hi))
      rw [entry, c.rc, mul_neg, ← mul_assoc, (hx j hj).2, zero_mul, neg_zero, zero_mul]
    rw [entry, ← mul_assoc, (hx i hi).1, zero_mul, zero_mul]
  symm
  apply Eq.trans _ (Finset.sum_subset (Finset.subset_univ s) (by
    intro i _ hi
    exact sum_eq_zero fun j _ => by rw [hzero i j (.inr hi),smul_zero]))
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single i (fun j _ hji => by rw [hzero i j (.inl (Ne.symm hji)),smul_zero]) (by simp)]
  rw [omega,c.blocks.mark hs hz hi]; rfl

theorem single {k : ℕ} (hn : Fintype.card ι = k+1) (M : Matrix ι ι ℂ) :
    c.form M * divided c.omega k = (∑ i, M i i) • divided c.omega (k+1) := by
  simpa using c.partial_trace (x := 1) (s := univ) (k := k)
    (by rw [card_univ, hn]) (by simp) M

/-- Ordered distinct pairs in the mixed top coefficient. -/
theorem double {k : ℕ} (hn : Fintype.card ι = k+2) (a : ι → ℂ) (M : Matrix ι ι ℂ) :
    c.form M * (c.diag a * divided c.omega k) =
      (∑ i, ∑ j, if i = j then 0 else a i * M j j) • divided c.omega (k+2) := by
  rw [← mul_assoc, ← (c.diag_commute a M).eq, diag, Finset.sum_mul, Finset.sum_mul, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  have hs : (univ.erase i).card = k+1 := by rw [card_erase_of_mem (mem_univ i),card_univ,hn]; omega
  have hx : ∀ l ∉ univ.erase i, c.block i * c.row l = 0 ∧ c.block i * c.col l = 0 := by
    intro l hl
    have : l = i := by simpa using hl
    subst l
    exact ⟨c.row_zero i i, c.col_zero i i⟩
  have hm : c.block i * divided c.omega (k+1) = divided c.omega (k+2) := by
    simpa [omega] using (c.blocks.mark (k := k+1) (s := univ) (x := 1) (by rw [card_univ,hn])
      (by simp) (mem_univ i)).symm
  have he : (∑ j, if i = j then 0 else a i * M j j) = a i * ∑ j ∈ univ.erase i, M j j := by
    rw [← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl, zero_add, Finset.mul_sum]
    exact sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)
  rw [smul_mul_assoc, smul_mul_assoc, c.partial_trace hs hx, hm, smul_smul, he]

end Cells
end DivisorNeighborhoods.Exterior
