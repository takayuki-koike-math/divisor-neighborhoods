module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Growth at points where the first k derivatives vanish

On a convex set where the derivative of order k+1 has norm bounded by C,
successive applications of the mean value inequality give the power k+1.
This also controls the Hausdorff dimension of the corresponding values.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.ScalarSard
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    {k : ℕ} {x y : E} {C : ℝ}

/-- The first k differentials vanish at this point. -/
def Vanish (k : ℕ) (f : E → F) (x : E) : Prop :=
  ∀ i < k, iteratedFDeriv ℝ (i+1) f x = 0

theorem Vanish.first (h : Vanish (k+1) f x) : fderiv ℝ f x = 0 := by
  rw [← norm_eq_zero,← norm_iteratedFDeriv_one,h 0 (Nat.succ_pos _),norm_zero]

theorem Vanish.deriv (h : Vanish (k+1) f x) : Vanish k (fderiv ℝ f) x := by
  intro i hi
  rw [← norm_eq_zero,norm_iteratedFDeriv_fderiv,h (i+1) (Nat.succ_lt_succ hi),norm_zero]

theorem Vanish.estimate (h : Vanish k f x) (ho : IsOpen U) (hv : Convex ℝ U)
    (hx : x ∈ U) (hy : y ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hc : 0 ≤ C)
    (hb : ∀ z ∈ U, ‖iteratedFDeriv ℝ (k+1) f z‖ ≤ C) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (k+1) := by
  have hd (z) (hz : z ∈ U) := (hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  induction k generalizing F y with
  | zero =>
    rw [pow_one]
    exact hv.norm_image_sub_le_of_norm_fderiv_le hd (fun z hz => by
      rw [← norm_iteratedFDeriv_one]; exact hb z hz) hx hy
  | succ k ih =>
    have hg : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by simp)
    have hg' (z) (hz : z ∈ U) := (hg.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have hb' (z) (hz : z ∈ U) : ‖iteratedFDeriv ℝ (k+1) (fderiv ℝ f) z‖ ≤ C := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb z hz
    let B := closedBall x ‖y - x‖
    have hm (z) (hz : z ∈ U ∩ B) : ‖fderiv ℝ f z‖ ≤ C * ‖y - x‖ ^ (k+1) := by
      have hr : ‖z - x‖ ≤ ‖y - x‖ := by rw [← dist_eq_norm]; exact hz.2
      have he := ih h.deriv hz.1 hg hb' hg'
      rw [h.first,sub_zero] at he
      exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) hc)
    rw [pow_succ _ (k+1),← mul_assoc]
    exact (hv.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_fderiv_le
      (fun z (hz : z ∈ U ∩ B) => hd z hz.1) hm ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
      ⟨hy,mem_closedBall.mpr (dist_eq_norm y x).le⟩

/-- All derivatives of positive order vanish. -/
def infinitelyFlat (f : E → F) (U : Set E) : Set E := {x | x ∈ U ∧ ∀ k, Vanish k f x}

theorem flat_holder (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ infinitelyFlat f U) (k : ℕ) :
    ∃ C : ℝ≥0, ∃ V ∈ 𝓝[infinitelyFlat f U] x, HolderOnWith C (↑(k+1 : ℕ)) f V := by
  let D := iteratedFDeriv ℝ (k+1) f
  have hc : ContinuousOn D U :=
    (hf.continuousOn_iteratedFDerivWithin (m := k+1) (by simp) ho.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen _ ho).symm
  let C : ℝ≥0 := ‖D x‖₊ + 1
  have hp : ‖D x‖ < C := by simp [C]
  have hm : ∀ᶠ z in 𝓝 x, ‖D z‖ < C :=
    (hc.continuousAt (ho.mem_nhds hx.1)).norm.tendsto.eventually_lt_const hp
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx.1) hm)
  have hs' : ball x r ⊆ U := hs.trans inter_subset_left
  refine ⟨C,ball x r ∩ infinitelyFlat f U,nhdsWithin_basis_ball.mem_of_mem hr,?_⟩
  intro z hz w hw
  have he := (hw.2.2 k).estimate isOpen_ball (convex_ball x r) hw.1 hz.1 (hf.mono hs') C.2
    (fun t ht => (show ‖D t‖ < C from (hs ht).2).le)
  rw [edist_dist,edist_dist,NNReal.coe_natCast,ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow dist_nonneg,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (show 0 ≤ (C : ℝ) from C.2)]
  rw [dist_eq_norm,dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal he

variable [FiniteDimensional ℝ E]

theorem dimH_flat_power (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    dimH (f '' infinitelyFlat f U) ≤ (Module.finrank ℝ E : ℝ≥0∞) / ↑(k+1 : ℕ) := by
  have : SecondCountableTopology E := inferInstance
  have hb := dimH_image_le_of_locally_holder_on (f := f) (s := infinitelyFlat f U)
    (r := ↑(k+1 : ℕ)) (by positivity) (fun _ hx => flat_holder ho hf hx k)
  have he := dimH_mono (subset_univ (infinitelyFlat f U))
  rw [Real.dimH_univ_eq_finrank] at he
  rw [ENNReal.coe_natCast] at hb
  exact hb.trans (ENNReal.div_le_div_right he _)

/-- In particular this part of the critical image has Hausdorff dimension zero. -/
theorem dimH_flat (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    dimH (f '' infinitelyFlat f U) = 0 := by
  let t := dimH (f '' infinitelyFlat f U)
  let d : ℝ≥0∞ := Module.finrank ℝ E
  have hd : d ≠ ⊤ := ENNReal.natCast_ne_top _
  by_contra hn
  have ht : t ≠ 0 := hn
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hd ht)
  have hk' : d / t < ↑(k+1 : ℕ) := hk.trans_le (Nat.cast_le.mpr (Nat.le_succ _))
  have he := (ENNReal.div_lt_iff (Or.inl ht) (Or.inr hd)).mp hk'
  rw [mul_comm] at he
  have hl : d / ↑(k+1 : ℕ) < t :=
    (ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inr hd)).mpr he
  exact hl.not_ge (dimH_flat_power ho hf k)

end DivisorNeighborhoods.ScalarSard
