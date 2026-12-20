module

public import Bridges.TraceGTGermV7

/-!
# Local algebra of weak derivatives at the face

A smaller common radius makes each pairing integrable before it is
split. Smooth multipliers need only be defined on the original ball:
the compactly supported test absorbs them without crossing the face.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence _root_.Metric
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i j : Fin (r+1)} {p : Box r} {R : ℝ} {m : ℕ}
    {φ f g d b a : Box r → ℝ}

theorem NearTest.mul (hf : NearTest i p R φ) (ha : ContDiffOn ℝ ∞ a (ball p R)) :
    NearTest i p R (a * φ) := by
  have hs : tsupport (a * φ) ⊆ tsupport φ := tsupport_mul_subset_right
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hs.trans hf.2.1,
    hf.2.2.mono' ((subset_tsupport _).trans hs)⟩
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact (ha.contDiffAt (isOpen_ball.mem_nhds (hf.2.1 hz).1)).mul (hf.1.contDiffAt)
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz))

private theorem d_contdiff (j : Fin (r+1)) (hf : ContDiffOn ℝ ∞ f (ball p R)) :
    ContDiffOn ℝ ∞ (partialR j f) (ball p R) :=
  (hf.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem NearTest.d_mul (hf : NearTest i p R φ) (ha : ContDiffOn ℝ ∞ a (ball p R))
    (j : Fin (r+1)) (z : Box r) :
    partialR j (a * φ) z = a z * partialR j φ z + partialR j a z * φ z := by
  by_cases hz : z ∈ tsupport φ
  · have hd := (ha.contDiffAt (isOpen_ball.mem_nhds (hf.2.1 hz).1)).differentiableAt (by simp)
    simp only [partialR,fderiv_mul hd (hf.1.differentiable (by simp) z),
      add_apply,smul_apply,smul_eq_mul]
    ring
  have hs : tsupport (a * φ) ⊆ tsupport φ := tsupport_mul_subset_right
  have hd (w : Box r → ℝ) (hw : tsupport w ⊆ tsupport φ) : partialR j w z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hw (tsupport_fderiv_apply_subset ℝ _ h)))
  rw [hd _ hs,hd _ Subset.rfl,image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero,add_zero]

private theorem l2_small (hf : NearL2 p f) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), MemLp f 2 (volume.restrict (ball p s)) := by
  obtain ⟨R,hR,hr⟩ := hf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with s hs
  exact hr.mono_measure (Measure.restrict_mono (ball_subset_ball (le_of_lt hs)) le_rfl)

private theorem derivative_small (hf : NearD i p j f d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ ψ, NearTest i p s ψ →
      (∫ z, f z * partialR j ψ z) = -(∫ z, d z * ψ z) := by
  obtain ⟨R,hR,hr⟩ := hf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with s hs
  exact fun ψ hψ => hr ψ (hψ.mono (le_of_lt hs))

private theorem positive_small : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin

private theorem bounded_small (ha : ContDiffOn ℝ ∞ a (ball p R)) (hr : 0 < R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), MemLp a ⊤ (volume.restrict (ball p s)) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with s hs
  have hc := ha.continuousOn.mono (closedBall_subset_ball (show s < R from hs))
  obtain ⟨C,hC⟩ := (isCompact_closedBall p s).exists_bound_of_continuousOn hc
  have : IsFiniteMeasure (volume.restrict (ball p s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine MemLp.of_bound ((hc.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact hC z (ball_subset_closedBall hz)

private theorem NearTest.integrable_pair (hφ : NearTest i p R φ)
    (hf : MemLp f 2 (volume.restrict (ball p R))) :
    Integrable (fun z => f z * φ z) volume := by
  have ht : MemLp φ 2 (volume.restrict (ball p R)) :=
    (memLp_two_iff_integrable_sq hφ.1.continuous.aestronglyMeasurable).mpr
      (((hφ.1.continuous.continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  have hs : Function.support (fun z => f z * φ z) ⊆ ball p R :=
    (subset_tsupport _).trans (tsupport_mul_subset_right.trans
      (hφ.2.1.trans inter_subset_left))
  exact (integrableOn_iff_integrable_of_support_subset hs).mp (hf.integrable_mul ht)

private theorem l2_add (hf : NearL2 p f) (hg : NearL2 p g) : NearL2 p (f+g) := by
  obtain ⟨s,⟨hs,hf'⟩,hg'⟩ := ((positive_small.and (l2_small hf)).and (l2_small hg)).exists
  exact ⟨s,hs,hf'.add hg'⟩

private theorem l2_mul (hf : NearL2 p f) (ha : ContDiffOn ℝ ∞ a (ball p R)) (hr : 0 < R) :
    NearL2 p (a*f) := by
  obtain ⟨s,⟨hs,hf'⟩,ha'⟩ := ((positive_small.and (l2_small hf)).and (bounded_small ha hr)).exists
  exact ⟨s,hs,ha'.mul hf'⟩

private theorem derivative_add (hf : NearL2 p f) (hg : NearL2 p g)
    (hd : NearL2 p d) (hb : NearL2 p b) (hfd : NearD i p j f d) (hgb : NearD i p j g b) :
    NearD i p j (f+g) (d+b) := by
  obtain ⟨s,hs,⟨hf',hg'⟩,⟨hd',hb'⟩,hfd',hgb'⟩ :=
    (positive_small.and (((l2_small hf).and (l2_small hg)).and
      (((l2_small hd).and (l2_small hb)).and ((derivative_small hfd).and
        (derivative_small hgb))))).exists
  refine ⟨s,hs,fun φ hφ => ?_⟩
  simp only [Pi.add_apply,add_mul]
  rw [integral_add ((hφ.partial j).integrable_pair hf') ((hφ.partial j).integrable_pair hg'),
    integral_add (hφ.integrable_pair hd') (hφ.integrable_pair hb'),hfd' φ hφ,hgb' φ hφ,neg_add]

theorem Regular.add (hf : Regular i p m f) (hg : Regular i p m g) : Regular i p m (f+g) := by
  induction m generalizing f g with
  | zero => exact l2_add hf hg
  | succ m ih =>
    refine ⟨l2_add hf.base hg.base,fun j => ?_⟩
    obtain ⟨d,hfd,hd⟩ := hf.2 j
    obtain ⟨b,hgb,hb⟩ := hg.2 j
    exact ⟨d+b,derivative_add hf.base hg.base hd.base hb.base hfd hgb,ih hd hb⟩

private theorem derivative_mul (hf : NearL2 p f) (hd : NearL2 p d)
    (hfd : NearD i p j f d) (ha : ContDiffOn ℝ ∞ a (ball p R)) (hr : 0 < R) :
    NearD i p j (a*f) (a*d + partialR j a * f) := by
  have hsR : ∀ᶠ s in 𝓝[>] (0:ℝ), s < R := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
  obtain ⟨s,⟨hs,hs'⟩,⟨hf',hd'⟩,hfd'⟩ :=
    ((positive_small.and hsR).and (((l2_small hf).and (l2_small hd)).and
      (derivative_small hfd))).exists
  refine ⟨s,hs,fun φ hφ => ?_⟩
  have ha' := ha.mono (ball_subset_ball hs'.le)
  have hda := d_contdiff j ha'
  have h := hfd' _ (hφ.mul ha')
  have hx := ((hφ.partial j).mul ha').integrable_pair hf'
  have hy := (hφ.mul hda).integrable_pair hf'
  have hz := (hφ.mul ha').integrable_pair hd'
  simp only [Pi.mul_apply] at hx hy hz
  simp_rw [hφ.d_mul ha' j,mul_add] at h
  rw [integral_add hx hy] at h
  simp only [Pi.mul_apply] at h
  have he (w y ψ : Box r → ℝ) (z) : w z * y z * ψ z = y z * (w z * ψ z) := by ring
  simp only [Pi.add_apply,Pi.mul_apply,add_mul,he a f (partialR j φ),he a d φ,
    he (partialR j a) f φ]
  rw [integral_add hz hy]
  linarith

theorem Regular.mul (hf : Regular i p m f) (ha : ContDiffOn ℝ ∞ a (ball p R)) (hr : 0 < R) :
    Regular i p m (a*f) := by
  induction m generalizing a f with
  | zero => exact l2_mul hf ha hr
  | succ m ih =>
    refine ⟨l2_mul hf.base ha hr,fun j => ?_⟩
    obtain ⟨d,hfd,hd⟩ := hf.2 j
    exact ⟨a*d + partialR j a * f,derivative_mul hf.base hd.base hfd ha hr,
      (ih hd ha).add (ih hf.down (d_contdiff j ha))⟩

theorem Regular.sub (hf : Regular i p m f) (hg : Regular i p m g) : Regular i p m (f-g) := by
  have h := hg.mul (a := fun _ => -1) (R := 1) contDiffOn_const zero_lt_one
  have he : (fun _ : Box r => (-1:ℝ)) * g = -g := by
    ext z
    simp
  rw [he] at h
  rw [sub_eq_add_neg]
  exact hf.add h

theorem Regular.smooth (hf : ContDiffOn ℝ ∞ f (ball p R)) (hr : 0 < R) :
    Regular i p m f := by
  have hbase (w : Box r → ℝ) (hw : ContDiffOn ℝ ∞ w (ball p R)) : NearL2 p w := by
    obtain ⟨s,hs,h⟩ := (positive_small.and (bounded_small hw hr)).exists
    have : IsFiniteMeasure (volume.restrict (ball p s)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact ⟨s,hs,h.mono_exponent le_top⟩
  induction m generalizing f with
  | zero => exact hbase f hf
  | succ m ih =>
    refine ⟨hbase f hf,fun j => ⟨partialR j f,?_,ih (d_contdiff j hf)⟩⟩
    refine ⟨R,hr,fun φ hφ => ?_⟩
    rw [← (hφ.partial j).pair,← hφ.pair]
    exact integrate_partial j hf hφ.1.contDiffOn (hφ.2.1.trans inter_subset_left)

theorem Regular.sum {α : Type*} (s : Finset α) {f : α → Box r → ℝ}
    (h : ∀ j, Regular i p m (f j)) : Regular i p m (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Regular.smooth (R := 1) contDiffOn_const zero_lt_one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
