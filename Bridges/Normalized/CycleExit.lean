module

public import Bridges.Normalized.CyclePair

/-!
# Escape near a repelling cycle

In the leaf construction of Koike, Forum Math., Remark 3.4, it is enough
to leave a fixed small disk. Cauchy's estimate for the return maps rules
out a neighborhood trapped in that disk in the expanding direction.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes.Cycle
open Filter _root_.Metric
open scoped Topology

theorem Pair.escape {f g : ℂ → ℂ} {x : ℂ} {m : ℕ} {ε : ℝ} (H : Pair f g ε)
    (hp : f^[m] x = x) (hd : 1 < ‖deriv (f^[m]) x‖) {r : ℝ} (hr : r ≤ ε)
    {P : ℂ → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, P y ∧ ∃ j : ℕ, r ≤ ‖f^[j] y‖ := by
  by_contra! hall
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hP
  have ha (j : ℕ) (y : ℂ) (hy : y ∈ closedBall x s) : AnalyticAt ℂ (f^[j]) y :=
    H.iterate fun i _ => (hall y (hsub hy) i).trans_le hr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r / s) hd
  have hdiff : DiffContOnCl ℂ (f^[m * n]) (ball x s) :=
    DifferentiableOn.diffContOnCl fun y hy =>
      (ha _ _ (closure_ball_subset_closedBall hy)).differentiableAt.differentiableWithinAt
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := r) hs hdiff
    (fun y hy => (hall y (hsub (sphere_subset_closedBall hy)) _).le)
  have hx := (ha m x (mem_closedBall_self hs.le)).differentiableAt.hasDerivAt
  rw [Function.iterate_mul,(HasDerivAt.iterate x hx hp n).deriv,norm_pow] at hbound
  exact hn.not_ge hbound

end DivisorNeighborhoods.Gamma.Family.Tubes.Cycle
