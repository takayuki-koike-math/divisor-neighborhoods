module

public import Bridges.Normalized.CycleTrap
public import Bridges.Normalized.CycleExit

/-!
# Finite cylinders approaching a compact leaf in the contracting direction
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

namespace Cycle

variable {f g : ℂ → ℂ} {x : ℂ} {m : ℕ} {ε : ℝ}

/-- One end is in the fixed outer annulus. The other end can be moved
arbitrarily far along the leaf while staying in a compact annulus
depending on the chosen cycle. The marked point does not move. -/
def Segments (f : ℂ → ℂ) (ε r : ℝ) (y : ℂ) : Prop :=
  ∃ (n : ℕ) (b : ℝ), 0 < b ∧ ∀ k : ℕ, ∃ w : ℕ → ℂ,
    (∀ j, j < k + n → f (w j) = w (j+1)) ∧
    (∀ j, j ≤ k + n → w j ≠ 0 ∧ ‖w j‖ < ε) ∧
    w k = y ∧ b ≤ ‖w 0‖ ∧ r ≤ ‖w (k+n)‖

private theorem join_segments (H : Pair f g ε) {y : ℂ} {b r : ℝ}
    (hb : 0 < b) (hg : ∀ j : ℕ, b ≤ ‖g^[j] y‖ ∧ ‖g^[j] y‖ < ε)
    {n : ℕ} (hf : ∀ j : ℕ, j ≤ n → ‖f^[j] y‖ < ε) (he : r ≤ ‖f^[n] y‖) :
    Segments f ε r y := by
  refine ⟨n,b,hb,fun k => ?_⟩
  let w := fun j => f^[j] (g^[k] y)
  have l (i : ℕ) (hi : i ≤ k) : w i = g^[k-i] y := by
    have e : g^[i] (g^[k-i] y) = g^[k] y := by
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le hi]
    have h : f^[i] (g^[i] (g^[k-i] y)) = g^[k-i] y :=
      H.flip.cancel fun j _ => by rw [← Function.iterate_add_apply]; exact (hg _).2
    rwa [e] at h
  have mid : w k = y := by simpa using l k le_rfl
  have t (i : ℕ) : w (k+i) = f^[i] y := by
    rw [show w (k+i) = f^[i] (w k) by
      unfold w; rw [add_comm, Function.iterate_add_apply],mid]
  have size (j : ℕ) (hj : j ≤ k+n) : ‖w j‖ < ε := by
    rcases le_total j k with hl | hr
    · rw [l j hl]; exact (hg _).2
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [t]; exact hf i (by omega)
  refine ⟨w,fun j _ => (Function.iterate_succ_apply' _ _ _).symm,
    fun j hj => ⟨H.not_zero (fun i hi => size i (hi.le.trans hj))
      (norm_pos_iff.mp (hb.trans_le (hg k).1)),size j hj⟩,mid,(hg k).1,?_⟩
  rwa [t]

theorem Pair.segments (H : Pair f g ε) (hx : x ≠ 0) (hm : 0 < m)
    (hp : f^[m] x = x) (hq : g^[m] x = x) (hg : ∀ j : ℕ, j ≤ m → ‖g^[j] x‖ < ε)
    (df : 1 < ‖deriv (f^[m]) x‖) (dg : ‖deriv (g^[m]) x‖ < 1)
    {r : ℝ} (hr : r ≤ ε) (hs : ∀ a, ‖a‖ < r → ‖f a‖ < ε)
    {P : ℂ → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, P y ∧ Segments f ε r y := by
  obtain ⟨b,hb,hb'⟩ := H.flip.trap hx hm hq hg dg
  obtain ⟨y,⟨hy,hg'⟩,he⟩ := H.escape hp df hr (hP.and hb')
  refine ⟨y,hy,join_segments H hb hg' ?_ (Nat.find_spec he)⟩
  intro j hj
  cases j with
  | zero => exact (hg' 0).2
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact hs _ (lt_of_not_ge (Nat.find_min he (by omega)))

/-- Either orientation of the orbit gives the cylinder used in
Remark 3.4. Only the expanding half has to leave the fixed disk. -/
theorem Pair.oriented (H : Pair f g ε) (hx : x ≠ 0) (hm : 0 < m)
    (hp : f^[m] x = x) (h : ∀ j : ℕ, j ≤ m → ‖f^[j] x‖ < ε)
    (hd : ‖deriv (f^[m]) x‖ ≠ 1)
    {r : ℝ} (hr : r ≤ ε) (hs : ∀ a, ‖a‖ < r → ‖f a‖ < ε ∧ ‖g a‖ < ε)
    {P : ℂ → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, P y ∧ (Segments f ε r y ∨ Segments g ε r y) := by
  obtain ⟨hq,hg,he⟩ := H.reverse hp h
  rcases hd.lt_or_gt with hd | hd
  · have hd' : 1 < ‖deriv (g^[m]) x‖ := by
      by_contra! hl
      exact he.not_lt ((mul_le_of_le_one_left
        (norm_nonneg (deriv (f^[m]) x)) hl).trans_lt hd)
    obtain ⟨y,hy,hw⟩ := H.flip.segments hx hm hq hp h hd' hd hr (fun a ha => (hs a ha).2) hP
    exact ⟨y,hy,.inr hw⟩
  · have hd' : ‖deriv (g^[m]) x‖ < 1 := by
      by_contra! hl
      exact he.symm.not_lt (hd.trans_le (le_mul_of_one_le_left
        (norm_nonneg (deriv (f^[m]) x)) hl))
    obtain ⟨y,hy,hw⟩ := H.segments hx hm hp hq hg hd hd' hr (fun a ha => (hs a ha).1) hP
    exact ⟨y,hy,.inl hw⟩

end Cycle

end DivisorNeighborhoods.Gamma.Family.Tubes
