module

public import Bridges.Normalized.GammaExample

/-!
# The finite orbit segment in Koike–Ogawa, §5

Separate the dynamical input from the argument on the suspension. Density
on the invariant boundary persists after discarding any finite initial
segment, so the return radius can be chosen before the approach to zero.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Set

/-- The part of the hedgehog results used in Koike–Ogawa, §5. The forward
orbit description incorporates the recurrence used there. This is an
explicit dynamical hypothesis, with no condition on a psh function. -/
def HedgehogInput (z : Circle) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Metric.ball 0 ε ∧
    holonomy z '' K = K ∧ BijOn (holonomy z) (frontier K) (frontier K) ∧
    0 ∈ frontier K ∧ ∃ x ∈ frontier K, x ≠ 0 ∧
      frontier K ⊆ closure (range (fun j : ℕ => (holonomy z)^[j] x))

/-- A segment in the punctured transverse disk with both endpoints away
from zero and an intermediate point arbitrarily close to zero. -/
theorem finite_excursion {z : Circle} (h : HedgehogInput z) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ (w : ℕ → ℂ) (m n : ℕ), m < n ∧
      (∀ j, j ≤ n → w j ≠ 0 ∧ ‖w j‖ < ε) ∧
      (∀ j, j < n → holonomy z (w j) = w (j + 1)) ∧
      δ ≤ ‖w 0‖ ∧ δ ≤ ‖w n‖ ∧ ‖w m‖ < η := by
  obtain ⟨K, hK, hsmall, _, hb, h0, x, hx, hx0, hdense⟩ := h ε he
  let w : ℕ → ℂ := fun j => (holonomy z)^[j] x
  have hstep (j : ℕ) : holonomy z (w j) = w (j + 1) :=
    (Function.iterate_succ_apply' (holonomy z) j x).symm
  have hw (j : ℕ) : w j ∈ frontier K := hb.mapsTo.iterate j hx
  have hne (j : ℕ) : w j ≠ 0 := by
    induction j with
    | zero => exact hx0
    | succ j ih =>
      rw [← hstep]
      exact fun e => ih (hb.injOn (hw j) h0 (e.trans (holonomy_zero z).symm))
  have hδ := half_pos (norm_pos_iff.mpr hx0)
  refine ⟨‖x‖ / 2, hδ, ?_⟩
  intro η hη
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hdense h0) η hη
  -- Pull x back by m + 1 steps, then push the dense orbit forward.
  obtain ⟨y, hy, hyx⟩ := hb.surjOn.iterate (m + 1) hx
  have hc : Continuous (holonomy z) := by unfold holonomy; fun_prop
  have htail : x ∈ closure (range (fun k => w (m + 1 + k))) := by
    rw [← hyx]
    refine map_mem_closure (hc.iterate (m + 1)) (hdense hy) ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, Function.iterate_add_apply _ _ _ _⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp htail _ hδ
  refine ⟨w, m, m + 1 + k, by omega, fun j _ => ⟨hne j, ?_⟩, fun j _ => hstep j,
    half_le_self (norm_nonneg x), ?_, ?_⟩
  · have hj := hsmall (hK.isClosed.frontier_subset (hw j))
    simpa only [Metric.mem_ball, dist_zero_right] using hj
  · rw [dist_eq_norm] at hk
    linarith only [hk, norm_sub_norm_le x (w (m + 1 + k))]
  · simpa only [dist_zero_left] using hm

end DivisorNeighborhoods.Gamma.Family.Tubes
