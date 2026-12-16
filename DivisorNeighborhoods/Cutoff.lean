module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The convex truncation at the start of §4 (v7, lines 1014–1025)

Integrating a smooth monotone transition gives a smooth convex function
which vanishes below the outer boundary threshold and has slope one on
the tail. Its composition with a potential preserves the growth estimate
(4.1). The construction and estimates in this file are scalar statements.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace DivisorNeighborhoods.Cutoff

/-- The function λ is the primitive of a translate of the smooth transition. -/
def truncate (c t : ℝ) : ℝ := ∫ s in c..t, Real.smoothTransition (s - c)

/-- The translation constant c₁ for the affine part. -/
def offset (c : ℝ) : ℝ := c + 1 - truncate c (c + 1)

variable {c t : ℝ}

theorem transition_continuous (c : ℝ) :
    Continuous (fun s : ℝ => Real.smoothTransition (s - c)) :=
  Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)

theorem hasDerivAt_truncate (c t : ℝ) :
    HasDerivAt (truncate c) (Real.smoothTransition (t - c)) t := by
  have h := transition_continuous c
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable c t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem deriv_truncate (c : ℝ) :
    deriv (truncate c) = fun s => Real.smoothTransition (s - c) :=
  funext fun t => (hasDerivAt_truncate c t).deriv

theorem differentiable_truncate (c : ℝ) : Differentiable ℝ (truncate c) :=
  fun t => (hasDerivAt_truncate c t).differentiableAt

theorem smooth_truncate (c : ℝ) : ContDiff ℝ ∞ (truncate c) := by
  refine contDiff_infty_iff_deriv.mpr ⟨differentiable_truncate c, ?_⟩
  rw [deriv_truncate]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem convex_truncate (c : ℝ) : ConvexOn ℝ Set.univ (truncate c) := by
  apply Monotone.convexOn_univ_of_deriv (differentiable_truncate c)
  rw [deriv_truncate]
  exact fun _ _ h => Real.smoothTransition.monotone (sub_le_sub h le_rfl)

theorem monotone_truncate (c : ℝ) : Monotone (truncate c) := by
  apply monotone_of_deriv_nonneg (differentiable_truncate c)
  rw [deriv_truncate]
  exact fun _ => Real.smoothTransition.nonneg _

theorem truncate_zero (ht : t ≤ c) : truncate c t = 0 := by
  calc
    truncate c t = ∫ _ in c..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_ge ht] at hs
      exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.2)
    _ = 0 := by simp

theorem truncate_nonneg (c t : ℝ) : 0 ≤ truncate c t := by
  rcases le_total t c with ht | ht
  · exact (truncate_zero ht).ge
  · exact (truncate_zero (le_refl c)).ge.trans (monotone_truncate c ht)

theorem truncate_le_sub (ht : c ≤ t) : truncate c t ≤ t - c := by
  calc
    truncate c t ≤ ∫ _ in c..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht ((transition_continuous c).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun _ _ => Real.smoothTransition.le_one _)
    _ = t - c := by simp

theorem offset_bounds (c : ℝ) : c ≤ offset c ∧ offset c ≤ c + 1 := by
  unfold offset
  constructor
  · linarith [truncate_le_sub (show c ≤ c + 1 by linarith)]
  · exact sub_le_self _ (truncate_nonneg _ _)

theorem truncate_affine (ht : c + 1 ≤ t) : truncate c t = t - offset c := by
  have h := transition_continuous c
  have htail : (∫ s in c + 1..t, Real.smoothTransition (s - c)) = t - (c + 1) := by
    calc
      _ = ∫ _ in c + 1..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
      _ = _ := by simp
  unfold offset truncate
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable c (c + 1))
    (h.intervalIntegrable (c + 1) t), htail]
  ring


/-- For a nonnegative threshold, λ(t) is bounded by the positive part of t.
A negative value of the input need not bound the truncated function. -/
theorem truncate_le_posPart (hc : 0 ≤ c) (t : ℝ) : truncate c t ≤ max t 0 := by
  rcases le_total t c with ht | ht
  · rw [truncate_zero ht]
    exact le_max_right _ _
  · exact (truncate_le_sub ht).trans ((sub_le_self _ hc).trans (le_max_left _ _))

/-- The truncation required before (4.1), including the constant c₁. -/
theorem exists_truncation (c : ℝ) (hc : 0 < c) :
    ∃ L : ℝ → ℝ, ∃ c₁ ∈ Set.Icc c (c + 1),
      ContDiff ℝ ∞ L ∧ ConvexOn ℝ Set.univ L ∧ Monotone L ∧
      (∀ t, 0 ≤ L t) ∧ (∀ t ≤ c, L t = 0) ∧
      (∀ t, c + 1 ≤ t → L t = t - c₁) ∧ (∀ t, L t ≤ max t 0) :=
  ⟨truncate c, offset c, offset_bounds c, smooth_truncate c, convex_truncate c,
    monotone_truncate c, truncate_nonneg c, fun _ ht => truncate_zero ht,
    fun _ ht => truncate_affine ht, truncate_le_posPart hc.le⟩

variable {α : Type*} {l : Filter α} {Φ : α → ℝ}

/-- The truncated potential is smooth on its domain. -/
theorem smooth_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (c : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (truncate c ∘ φ) :=
  (smooth_truncate c).comp hφ

/-- Vanishing near the outer boundary when the potential stays below c. -/
theorem comp_zero (hΦ : ∀ᶠ x in l, Φ x ≤ c) : truncate c ∘ Φ =ᶠ[l] 0 :=
  hΦ.mono fun _ hx => truncate_zero hx

/-- Near the divisor the two potentials differ by a constant. -/
theorem comp_affine (c : ℝ) (hΦ : Tendsto Φ l atTop) :
    truncate c ∘ Φ =ᶠ[l] fun x => Φ x - offset c :=
  (hΦ.eventually (eventually_ge_atTop (c + 1))).mono fun _ hx => truncate_affine hx

theorem comp_tendsto (c : ℝ) (hΦ : Tendsto Φ l atTop) :
    Tendsto (truncate c ∘ Φ) l atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [comp_affine c hΦ, hΦ.eventually (eventually_ge_atTop (a + offset c))]
    with x hx hy
  rw [hx]
  exact le_sub_iff_add_le.mpr hy

/-- Equation (4.1) with the original growth constant and positive radius. -/
theorem power_bound {C b : ℝ} {r : α → ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hΦ : ∀ᶠ x in l, 0 < r x ∧ Φ x ≤ C * (r x) ^ (-b)) :
    ∀ᶠ x in l, 0 ≤ (truncate c ∘ Φ) x ∧ (truncate c ∘ Φ) x ≤ C * (r x) ^ (-b) := by
  filter_upwards [hΦ] with x hx
  exact ⟨truncate_nonneg _ _, (truncate_le_posPart hc.le _).trans
    (max_le hx.2 (mul_nonneg hC (Real.rpow_nonneg hx.1.le _)))⟩

end DivisorNeighborhoods.Cutoff
