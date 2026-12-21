module

public import Bridges.Normalized.GammaExample

/-!
# A transverse disc in the argument of Koike–Ogawa, §5

At a point where the restriction is finite, continuity bounds it near
the centre. Apply the ANNS submean maximum principle to the positive
part after adding a logarithmic barrier, then let its coefficient tend
to zero. This uses subharmonicity only off the curve.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.OneVariable Filter _root_.Metric Set InnerProductSpace MeasureTheory Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- The maximum estimate at the missing point of the transverse disc. -/
theorem punctured_bound {g : ℂ → WithTop ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g (closedBall 0 r)) (h0 : g 0 ≠ ⊤) {f : ℂ → ℝ}
    (he : ∀ w ∈ closedBall 0 r, w ≠ 0 → g w = ↑(f w))
    (hs : SubharmonicOn (Disc.finite f) (ball 0 r \ {0}))
    {M : ℝ} (hm : ∀ w ∈ sphere 0 r, g w ≤ ↑M) : g 0 ≤ ↑M := by
  let a := (g 0).untop h0
  have ha : g 0 = ↑a := (WithTop.coe_untop _ h0).symm
  have hcont := hc.continuousAt (closedBall_mem_nhds (0 : ℂ) hr)
  have hf : ContinuousOn f (closedBall 0 r \ {0}) := by
    apply WithTop.isEmbedding_coe.isInducing.continuousOn_iff.mpr
    exact (hc.mono sdiff_subset).congr fun w hw => (he w hw.1 hw.2).symm
  have hsub : ball (0 : ℂ) r \ {0} ⊆ closedBall 0 r \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  have hb (z : ℂ) (hz : z ∈ ball 0 r \ {0}) (ε : ℝ) (hε : 0 < ε) :
      f z ≤ M - ε * (log ‖z‖ - log r) := by
    let v : ℂ → ℝ := (fun _ => M) - ε • ((fun w : ℂ => log ‖w‖) - fun _ => log r)
    have hv : HarmonicOnNhd v ({0}ᶜ : Set ℂ) := fun _ h =>
      (harmonicAt_const M).sub
        (((analyticAt_id.harmonicAt_log_norm h).sub (harmonicAt_const (log r))).const_smul)
    let u := fun w : ℂ => if w = 0 then (0 : ℝ) else max 0 (f w - v w)
    have hu (w : ℂ) (hw : w ≠ 0) : u w = max 0 (f w - v w) := ite_eq_right hw
    have hnn (w : ℂ) : 0 ≤ u w := by
      by_cases hw : w = 0
      · simp [u,hw]
      · rw [hu w hw]
        exact le_max_left _ _
    have hnear : u =ᶠ[𝓝 0] fun _ => 0 := by
      let L := (M - (a + 1)) / ε + log r
      have ht : g 0 < ↑(a + 1) := by rw [ha]; exact WithTop.coe_lt_coe.mpr (by linarith)
      filter_upwards [hcont.eventually (gt_mem_nhds ht),closedBall_mem_nhds (0 : ℂ) hr,
        ball_mem_nhds (0 : ℂ) (exp_pos L)] with w hw hd hn
      by_cases hw' : w = 0
      · simp [u,hw']
      rw [hu w hw']
      apply max_eq_left
      rw [he w hd hw'] at hw
      have hfw := WithTop.coe_lt_coe.mp hw
      have hl : log ‖w‖ ≤ L := (log_le_iff_le_exp (norm_pos_iff.mpr hw')).mpr
        (by simpa using (mem_ball.mp hn).le)
      have hl' := (le_div_iff₀ hε).mp (show log ‖w‖ - log r ≤ (M - (a+1)) / ε from
        sub_le_iff_le_add.mpr hl)
      change f w - (M - ε * (log ‖w‖ - log r)) ≤ 0
      linarith
    have hcu : ContinuousOn u (closedBall 0 r) := by
      intro w hw
      by_cases h : w = 0
      · subst w
        exact (continuousAt_const.congr hnear.symm).continuousWithinAt
      have hv' := hv.continuousOn.mono
        (show closedBall (0 : ℂ) r \ {0} ⊆ {0}ᶜ from fun _ hy => hy.2)
      have hmax : ContinuousOn (fun y => max 0 (f y - v y)) (closedBall 0 r \ {0}) := by
        fun_prop
      have hmax' : ContinuousOn u (closedBall 0 r \ {0}) :=
        hmax.congr fun y hy => hu y hy.2
      exact (hmax' w ⟨hw,h⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h)))
    have hm' : u z ≤ 0 := by
      refine submean_maximum hcu.upperSemicontinuousOn ?_ ?_ (ball_subset_closedBall hz.1)
      · intro w hw
        have hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), CircleIntegrable u w s ∧ 0 ≤ circleAverage u w s := by
          filter_upwards [small_discs (isOpen_ball.mem_nhds hw)] with s hs'
          have hi' : CircleIntegrable u w s := by
            apply ContinuousOn.circleIntegrable'
            rw [abs_of_pos hs'.1]
            exact hcu.mono (sphere_subset_closedBall.trans (hs'.2.trans ball_subset_closedBall))
          refine ⟨hi',?_⟩
          simpa only [circleAverage_const] using
            circleAverage_mono (circleIntegrable_const 0 w s) hi' (fun y _ => hnn y)
        by_cases hw' : w = 0
        · simpa [u,hw'] using hi
        have hd : ball (0 : ℂ) r \ {0} ∈ 𝓝 w :=
          (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hw,hw'⟩
        filter_upwards [hi,small_discs hd] with s hi' hd'
        have hsp : sphere w |s| ⊆ ball 0 r \ {0} := by
          rw [abs_of_pos hd'.1]
          exact sphere_subset_closedBall.trans hd'.2
        have hv' := hv.mono (show closedBall w |s| ⊆ ({0}ᶜ : Set ℂ) by
          rw [abs_of_pos hd'.1]
          exact fun _ hy => (hd'.2 hy).2)
        have hfi := (hf.mono (hsp.trans hsub)).circleIntegrable'
        have hvi := (hv'.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
        refine ⟨hi'.1,?_⟩
        rw [hu w hw']
        refine max_le hi'.2 ((sub_le_sub (Disc.mean (hf.mono hsub) hs hd') (le_refl (v w))).trans ?_)
        have hmean := circleAverage_mono (hfi.sub hvi) hi'.1 (fun y hy => by
          rw [hu y (hsp hy).2]
          exact le_max_right _ _)
        rw [circleAverage_sub hfi hvi,hv'.circleAverage_eq] at hmean
        exact hmean
      · intro w hw
        have hnorm : ‖w‖ = r := by simpa using mem_sphere.mp hw
        have hw' := norm_pos_iff.mp (hnorm.symm ▸ hr : 0 < ‖w‖)
        have hmw := hm w hw
        rw [he w (sphere_subset_closedBall hw) hw'] at hmw
        rw [hu w hw']
        change max 0 (f w - (M - ε * (log ‖w‖ - log r))) ≤ 0
        simpa [hnorm] using sub_nonpos.mpr (WithTop.coe_le_coe.mp hmw)
    rw [hu z hz.2] at hm'
    exact sub_nonpos.mp (le_trans (le_max_right _ _) hm')
  apply le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr),
    self_mem_nhdsWithin] with z hz hz'
  rw [he z (ball_subset_closedBall hz) hz']
  apply WithTop.coe_le_coe.mpr
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ge_of_tendsto (tendsto_const_nhds (x := M) |>.sub
    (ht.mul_const (log ‖z‖ - log r))) (eventually_mem_nhdsWithin.mono (hb z ⟨hz,hz'⟩))

end DivisorNeighborhoods.Gamma.Family.Tubes
