module

public import Bridges.Normalized.LeafCylinder
public import Bridges.Normalized.AffineCylinder

/-!
# Comparison along a finite orbit with different end bounds

Use the same holomorphic lifts and seam identities as in the proof with a
common bound on both end circles.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem affine_leaf_bound {z : Circle} (T : StripTest z) {w : ℕ → ℂ} {m n : ℕ}
    (hm : m ≤ n) (hpos : 0 < n)
    (hw : ∀ j, j < n → holonomy z (w j) = w (j + 1))
    (hn : ∀ j, j ≤ n → w j ≠ 0)
    (hu : ∀ j, j ≤ n → ∀ a : ℂ, a.im ∈ Icc (0 : ℝ) 1 → (a,w j) ∈ T.U)
    {A B : ℝ} (h0 : ∀ a : ℂ, a.im = 0 → T.f (a,w 0) ≤ A)
    (ht : ∀ a : ℂ, a.im = 0 → T.f (a,w n) ≤ B) :
    (n : ℝ) * T.f (0,w m) ≤ ((n : ℝ) - m) * A + (m : ℝ) * B := by
  obtain ⟨F,hc,hp,hs,level⟩ := leaf_cylinder T hw hn hu
  have ha (p : ℂ) (h : p.im = 0) : F p ≤ A := by
    rw [level (Nat.zero_le n) (by simpa using h)]
    exact h0 _ (by simp [band_im,h])
  have hb (p : ℂ) (h : p.im = n) : F p ≤ B := by
    rw [level le_rfl h]
    exact ht _ (by simp [band_im,h])
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have hmid : ((m : ℂ) * Complex.I).im = m := by simp
  have bound := affine_cylinder_bound hn' hc hp hs ha hb
    (z := (m : ℂ) * Complex.I) (by rw [hmid]; exact ⟨by positivity,by exact_mod_cast hm⟩)
  simpa only [level hm hmid,band,sub_self,hmid] using bound

end DivisorNeighborhoods.Gamma.Family.Tubes
