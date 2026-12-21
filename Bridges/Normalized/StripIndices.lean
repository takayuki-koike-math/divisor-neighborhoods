module

public import Bridges.Normalized.GammaExample

/-!
# Strip coordinates for a finite holonomy orbit

Reduce horizontal translations by the first period of the marked ANNS
suspension. In the other direction, use the orbit equation precisely
when two representatives lie on adjacent sheets of the strip.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Set

def band (j : ℕ) (p : ℂ) : ℂ := p - (j : ℂ) * Complex.I

def row (n : ℕ) (p : ℂ) : ℕ := min ⌊p.im⌋₊ n

theorem band_im (j : ℕ) (p : ℂ) : (band j p).im = p.im - (j : ℝ) := by
  simp [band]

theorem row_mem {p : ℂ} {n : ℕ} (hp : 0 ≤ p.im ∧ p.im ≤ (n : ℝ)) :
    (band (row n p) p).im ∈ Icc (0 : ℝ) 1 := by
  have h : ⌊p.im⌋₊ ≤ n := by exact_mod_cast (Nat.floor_le hp.1).trans hp.2
  rw [band_im, row, min_eq_left h]
  exact ⟨sub_nonneg.mpr (Nat.floor_le hp.1), by linarith [Nat.lt_floor_add_one p.im]⟩

theorem row_add (n : ℕ) (p : ℂ) : row n (p + 1) = row n p := by
  simp [row]

theorem row_int {m n : ℕ} (h : m ≤ n) : row n ((m : ℂ) * Complex.I) = m := by
  simp [row, min_eq_left h]

theorem row_le (n : ℕ) (p : ℂ) : row n p ≤ n := min_le_right _ _

theorem shift_rel (z : Circle) (a w : ℂ) (n : ℤ) :
    (MarkedFiber.model z).Related (a,w) (a - (n : ℂ),w) := by
  have hn : (MarkedFiber.model z).base n = 0 := by
    simpa using (MarkedFiber.model z).period n 0
  exact ⟨by simp [map_sub, hn], .inl ⟨by simp, rfl⟩⟩

theorem shift_add_rel (z : Circle) (a w : ℂ) :
    (MarkedFiber.model z).Related (a + 1,w) (a,w) :=
  ⟨by simp [map_add, (MarkedFiber.model z).one], .inl ⟨by simp, rfl⟩⟩

/-- The ANNS overlap alternatives give the only three possible index
differences. The orientation is that of the second marked generator. -/
theorem band_rel {z : Circle} {w : ℕ → ℂ} {n : ℕ}
    (hw : ∀ j, j < n → holonomy z (w j) = w (j + 1))
    {p : ℂ} {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n)
    (ha : band j p ∈ (MarkedFiber.model z).strip)
    (hb : band k p ∈ (MarkedFiber.model z).strip) :
    (MarkedFiber.model z).Related (band j p,w j) (band k p,w k) := by
  have hbase (r : ℕ) : (MarkedFiber.model z).base (band r p) =
      (MarkedFiber.model z).base p := by
    have ht : (MarkedFiber.model z).base ((r : ℂ) * Complex.I) = 0 := by
      simpa [MarkedFiber.periods] using (MarkedFiber.model z).period 0 (r : ℤ)
    rw [band, map_sub, ht, sub_zero]
  have he := (hbase j).trans (hbase k).symm
  refine ⟨he, ?_⟩
  rcases (MarkedFiber.model z).alternatives ha hb he with e | e | e
  · refine .inl ⟨e, ?_⟩
    simp only [band_im] at e
    exact congrArg w (by exact_mod_cast (show (j : ℝ) = k by linarith))
  · refine .inr (.inl ⟨e, ?_⟩)
    simp only [band_im, MarkedFiber.periods, Complex.I_im] at e
    have hjk : j = k + 1 := by exact_mod_cast (show (j : ℝ) = k + 1 by linarith)
    change w j = (MarkedFiber.model z).f (w k)
    rw [MarkedFiber.fiber, hjk, hw k (by omega)]
  · refine .inr (.inr ⟨e, ?_⟩)
    simp only [band_im, MarkedFiber.periods, Complex.I_im] at e
    have hkj : k = j + 1 := by exact_mod_cast (show (k : ℝ) = j + 1 by linarith)
    change w k = (MarkedFiber.model z).f (w j)
    rw [MarkedFiber.fiber, hkj, hw j (by omega)]

end DivisorNeighborhoods.Gamma.Family.Tubes
