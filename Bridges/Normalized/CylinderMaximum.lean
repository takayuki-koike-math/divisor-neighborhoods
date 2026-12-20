module

public import Bridges.Normalized.GammaExample

/-!
# The maximum principle on a compact cylinder

For the leafwise comparison in Koike–Ogawa §5, work on the strip before
quotienting by the real period. The strict submean argument of ANNS I uses
a quadratic perturbation. Here it must be independent of the real coordinate.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.OneVariable _root_.Metric Real Filter Set InnerProductSpace
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem periodic_max {g : ℂ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn g {w : ℂ | a ≤ w.im ∧ w.im ≤ b}) (hp : Function.Periodic g 1) :
    ∃ x : ℂ, (a ≤ x.im ∧ x.im ≤ b) ∧ ∀ w : ℂ, a ≤ w.im ∧ w.im ≤ b → g w ≤ g x := by
  let K := {w : ℂ | w.re ∈ Icc (0 : ℝ) 1 ∧ w.im ∈ Icc a b}
  have hk : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hn : K.Nonempty := ⟨a * Complex.I, by simp [K, hab.le]⟩
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hn (hc.mono fun _ hw => hw.2)
  refine ⟨x,hx.2,?_⟩
  intro w hw
  rw [← (hp.int_mul ⌊w.re⌋).sub_eq w]
  apply hmax
  simp only [K, mem_ofPred_eq, mem_Icc, mul_one, Complex.sub_re, Complex.intCast_re,
    Complex.sub_im, Complex.intCast_im, sub_zero]
  exact ⟨⟨sub_nonneg.mpr (Int.floor_le w.re), by linarith [Int.lt_floor_add_one w.re]⟩,hw⟩

private theorem mean_im_square (x : ℂ) (r : ℝ) :
    circleAverage (fun w : ℂ => 2 * w.im ^ 2) x r = 2 * x.im ^ 2 + r ^ 2 := by
  have hh : HarmonicOnNhd (fun w : ℂ => (w ^ 2).re) (closedBall x |r|) :=
    fun w _ => (show AnalyticAt ℂ (fun z : ℂ => z ^ 2) w by fun_prop).harmonicAt_re
  have hn : CircleIntegrable (fun w : ℂ => ‖w‖ ^ 2) x r :=
    (show Continuous (fun w : ℂ => ‖w‖ ^ 2) by fun_prop).continuousOn.circleIntegrable'
  have hi : CircleIntegrable (fun w : ℂ => (w ^ 2).re) x r :=
    (hh.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have e (w : ℂ) : 2 * w.im ^ 2 = ‖w‖ ^ 2 - (w ^ 2).re := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two w, Complex.mul_re]
    ring
  rw [show (fun w : ℂ => 2 * w.im ^ 2) =
       (fun w : ℂ => ‖w‖ ^ 2) - (fun w : ℂ => (w ^ 2).re) from funext e,
    circleAverage_sub hn hi, circle_norm, hh.circleAverage_eq, e x]
  ring

/-- A continuous function on a closed cylinder, subharmonic on its interior,
is bounded above by a common bound on the two boundary circles. -/
theorem cylinder_bound {f : ℂ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f {z : ℂ | a ≤ z.im ∧ z.im ≤ b}) (hp : Function.Periodic f 1)
    (hs : SubharmonicOn (Disc.finite f) {z : ℂ | a < z.im ∧ z.im < b})
    {M : ℝ} (ha : ∀ z : ℂ, z.im = a → f z ≤ M) (hb : ∀ z : ℂ, z.im = b → f z ≤ M)
    {z : ℂ} (hz : a ≤ z.im ∧ z.im ≤ b) : f z ≤ M := by
  let q := fun w : ℂ => 2 * w.im ^ 2
  let B := max (2 * a ^ 2) (2 * b ^ 2)
  suffices ∀ ε : ℝ, 0 < ε → f z + ε * q z ≤ M + ε * B by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 := (tendsto_const_nhds (x := f z)).add (h0.mul_const (q z))
    have h2 := (tendsto_const_nhds (x := M)).add (h0.mul_const B)
    simpa using le_of_tendsto_of_tendsto h1 h2 (eventually_mem_nhdsWithin.mono this)
  intro ε hε
  let p := ε • q
  have cp : Continuous p := by unfold p q; fun_prop
  have pp : Function.Periodic (f + p) 1 := by
    intro w
    simp [p,q,hp w]
  obtain ⟨x,hx,hm⟩ := periodic_max hab (hc.add cp.continuousOn) pp
  apply (hm z hz).trans
  rcases hx.1.eq_or_lt with he|hl
  · exact add_le_add (ha x he.symm) (mul_le_mul_of_nonneg_left
      (show q x ≤ B by simpa only [q,← he] using (le_max_left (2 * a ^ 2) (2 * b ^ 2))) hε.le)
  rcases hx.2.eq_or_lt with he|hu
  · exact add_le_add (hb x he) (mul_le_mul_of_nonneg_left
      (show q x ≤ B by simpa only [q,he] using (le_max_right (2 * a ^ 2) (2 * b ^ 2))) hε.le)
  let U := {w : ℂ | a < w.im ∧ w.im < b}
  have ho : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hsub : U ⊆ {w : ℂ | a ≤ w.im ∧ w.im ≤ b} := fun _ hw => ⟨hw.1.le,hw.2.le⟩
  obtain ⟨r,hr,hball⟩ := (small_discs (ho.mem_nhds (show x ∈ U from ⟨hl,hu⟩))).exists
  have hmean := Disc.mean (hc.mono hsub) hs ⟨hr,hball⟩
  have hi : CircleIntegrable f x r := by
    apply ContinuousOn.circleIntegrable'
    rw [abs_of_pos hr]
    exact hc.mono (sphere_subset_closedBall.trans (hball.trans hsub))
  have hj : CircleIntegrable p x r := cp.continuousOn.circleIntegrable'
  have hle := circleAverage_mono (hi.add hj) (circleIntegrable_const ((f+p) x) x r)
    (fun w hw => hm w (hsub (hball (sphere_subset_closedBall
      (show w ∈ sphere x r by rwa [abs_of_pos hr] at hw)))))
  have hpmean : circleAverage p x r = ε * (q x + r ^ 2) := by
    unfold p q
    rw [circleAverage_smul, mean_im_square]
    rfl
  rw [circleAverage_add hi hj, circleAverage_const, hpmean] at hle
  change circleAverage f x r + ε * (q x + r ^ 2) ≤ f x + ε * q x at hle
  exfalso
  linarith [mul_pos hε (sq_pos_of_pos hr)]

end DivisorNeighborhoods.Gamma.Family.Tubes
