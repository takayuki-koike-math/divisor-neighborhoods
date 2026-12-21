module

public import Bridges.Normalized.CycleBound
public import Bridges.Normalized.TranscendentalCycle
public import Bridges.Normalized.SmallCycles
public import Bridges.Normalized.CycleChoice

/-!
# The finite value needed in Theorem 1.2(3) by the small-cycle argument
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


/-- Keep every open condition of Lemma 3.1 and refine the Baire choice
using Ueda's approximation conditions. -/
def CycleParameter (z : Circle) : Prop :=
  ¬ RootParameter z ∧ Transcendental ℚ (z : ℂ) ∧
    ∀ j : ℕ, z ∈ smallSet (1 / ((j : ℝ) + 1))

theorem select_cycles (G : ℕ → Set Circle) (ho : ∀ j, IsOpen (G j))
    (hr : ∀ j z, RootParameter z → z ∈ G j) :
    ∃ z : Circle, (∀ j, z ∈ G j) ∧ CycleParameter z := by
  obtain ⟨z,hg,hs,hn,ht⟩ := choose_cycle_parameter G
    (fun j => smallSet (1 / ((j : ℝ) + 1))) ho hr (fun _ => small_open (by positivity))
    (fun _ _ hz => small_root (by positivity) hz)
  exact ⟨z,hg,hn,ht,hs⟩

/-- Remark 3.4 in Koike, Forum Math., applied to the two periods of v7.
We may reverse the direction of the second generator. -/
theorem finite_by_cycles {z : Circle} (T : StripTest z) (hz : CycleParameter z) :
    T.g (0,0) ≠ ⊤ := by
  obtain ⟨R,hR,hU⟩ := T.radius
  obtain ⟨g,ε,hε,hR',H⟩ := Cycle.local_pair z hR
  have hu (a : ℂ) (ha : a.im ∈ Icc (0 : ℝ) 1) (w : ℂ) (hw : ‖w‖ ≤ ε) :=
    hU a ha w (hw.trans hR')
  have hzero : ‖(0 : ℂ)‖ < ε := by simpa using hε
  have he : ∀ᶠ a in 𝓝 (0 : ℂ), ‖holonomy z a‖ < ε ∧ ‖g a‖ < ε :=
    ((H.hol _ hzero).continuousAt.norm.eventually
      (gt_mem_nhds (by simpa only [H.fixed] using hzero))).and
    ((H.inv _ hzero).continuousAt.norm.eventually
      (gt_mem_nhds (by simpa only [H.back] using hzero)))
  obtain ⟨s,hs,hsmall⟩ := Metric.eventually_nhds_iff.mp he
  let r := min s ε
  have hr : 0 < r := lt_min hs hε
  have hc (a : ℂ) (ha : ‖a‖ < r) : ‖holonomy z a‖ < ε ∧ ‖g a‖ < ε :=
    hsmall (by simpa using (lt_min_iff.mp ha).1)
  obtain ⟨M,hM⟩ := T.end_bound hr hu
  intro ht
  have hcont : ContinuousAt (fun w : ℂ => T.g (0,w)) 0 :=
    (T.cont.continuousAt (T.op.mem_nhds (hu 0 (by simp) 0 hzero.le))).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hgt : (M : WithTop ℝ) < T.g (0,0) := by rw [ht]; exact WithTop.coe_lt_top _
  obtain ⟨η,hη,hhigh⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (lt_mem_nhds hgt))
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (lt_min (lt_min hη hε) zero_lt_one)
  obtain ⟨h',hone⟩ := lt_min_iff.mp hj
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h'
  obtain ⟨m,x,hm,hx,hp,h⟩ := small_cycle hz.1 (by positivity) hone.le (hz.2.2 j)
  have hn := cycle_non_neutral hz.2.1 hm hx hp
  have hnear : ∀ᶠ y in 𝓝 x, ‖y‖ < η := continuousAt_id.norm.eventually
    (gt_mem_nhds ((h 0 (Nat.zero_le _)).trans ha))
  obtain ⟨y,hy,hw⟩ := H.oriented hx hm hp (fun i hi => (h i hi).trans hb)
    hn (min_le_right s ε) hc hnear
  have hv : (M : WithTop ℝ) < T.g (0,y) :=
    hhigh (show y ∈ Metric.ball 0 η by simpa using hy)
  apply hv.not_ge
  rcases hw with h₁ | h₂
  · exact segment_bound T H (.inl rfl) hu hM h₁
  · exact segment_bound T H.flip (.inr rfl) hu hM h₂

end DivisorNeighborhoods.Gamma.Family.Tubes
