module

public import Bridges.UniqueVolume
public import Bridges.SublevelStokes

/-!
# The strict sublevel integral uses the Kähler measure

Approximate the indicator from below. Each approximant is continuous at
the boundary. Only integrability on the strict sublevel is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory Exterior OrientedAtlasIntegral
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] {c : A → OpenPartialHomeomorph X (Box n)}
    {d : B → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

namespace Boundary

def approach (l : ℕ) (z : ℝ) : ℝ := Real.smoothTransition ((l : ℝ) * z)

theorem approach_zero (l : ℕ) {z : ℝ} (hz : z ≤ 0) : approach l z = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz)

theorem approach_one {z : ℝ} (hz : 0 < z) : ∀ᶠ l in atTop, approach l z = 1 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hz).eventually
    (eventually_ge_atTop 1)] with l hl
  exact Real.smoothTransition.one_of_one_le hl

theorem continuous_approach (l : ℕ) : Continuous (approach l) :=
  Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)

omit [TopologicalSpace X] in
theorem approach_integral [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (hf : AEMeasurable f ν) {g : X → ℂ} (hg : Integrable g ν) (t : ℝ) :
    Tendsto (fun l => ∫ x, approach l (t - f x) • g x ∂ν) atTop
      (𝓝 (∫ x, {y | f y < t}.indicator g x ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · intro l
    exact ((continuous_approach l).measurable.comp_aemeasurable
      (aemeasurable_const.sub hf)).aestronglyMeasurable.smul hg.aestronglyMeasurable
  · exact hg.norm
  · intro l
    filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ approach l (t - f x)
      from Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards with x
    by_cases h : f x < t
    · rw [indicator_of_mem (show x ∈ {y | f y < t} from h)]
      apply tendsto_const_nhds.congr'
      filter_upwards [approach_one (sub_pos.mpr h)] with l hl
      rw [hl,one_smul]
    · rw [indicator_of_notMem (show x ∉ {y | f y < t} from h)]
      simp only [approach_zero _ (sub_nonpos.mpr (le_of_not_gt h)),zero_smul]
      exact tendsto_const_nhds

variable [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    [T2Space X] [SigmaCompactSpace X] [ChartedSpace (Box n) X] [IsManifold 𝓘(ℝ,Box n) ∞ X]
    {v : A → Box n → ℂ} {K : TopologicalSpace.Compacts X}
    {g : X → ℂ} {f : X → ℝ} {t : ℝ}

omit [ChartedSpace (Box n) X] [IsManifold 𝓘(ℝ,Box n) ∞ X] [SigmaCompactSpace X] in
theorem approach_global (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ x ∉ K, f x < t → g x = 0) (ν : Measure X) [IsFiniteMeasureOnCompacts ν] :
    IntegrableOn g {x | f x < t} ν ∧
    Tendsto (fun l => ∫ x, approach l (t - f x) • g x ∂ν) atTop
      (𝓝 (∫ x in {z | f z < t}, g x ∂ν)) := by
  let S := {z | f z < t}
  have hm : MeasurableSet S := (isOpen_lt hf continuous_const).measurableSet
  have hi : IntegrableOn g S ν :=
    (hg.continuousOn.integrableOn_compact K.isCompact).of_forall_sdiff_eq_zero hm
      (fun x hx => hs _ hx.2 hx.1)
  refine ⟨hi,?_⟩
  rw [← integral_indicator hm]
  have hh := approach_integral hf.aemeasurable (hi.integrable_indicator hm) t
  change Tendsto _ _ (𝓝 (∫ x, S.indicator (S.indicator g) x ∂ν)) at hh
  rw [indicator_indicator,inter_self] at hh
  apply hh.congr'
  filter_upwards with l
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  by_cases hx : f x < t
  · rw [indicator_of_mem (show x ∈ S from hx)]
  · simp [approach_zero _ (sub_nonpos.mpr (le_of_not_gt hx))]


theorem strict_measure (C : OrientedCover c) (hv : VolumeCharts c volume ν v)
    (hvol : ∀ i, ContinuousOn (v i) (c i).target)
    (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ x ∉ K, f x < t → g x = 0) (a : A → Box n → ℂ)
    (ha : ∀ i y, y ∈ (c i).target → a i y = g ((c i).symm y) * v i y) :
    IntegrableOn g {x | f x < t} ν ∧
    strictIntegral C K f t a = ∫ x in {z | f z < t}, g x ∂ν := by
  obtain ⟨hi,ht⟩ := approach_global hf hg hs ν
  refine ⟨hi,tendsto_nhds_unique ?_ ht⟩
  let P := compactPartition c C K
  let F := fun l i y => approach l (t - f ((c i).symm y)) • a i y
  have he (l : ℕ) :
      (∫ x, approach l (t - f x) • g x ∂ν) =
      OrientedAtlasIntegral.integral c volume C K (F l) := by
    refine hv.compute C K (F l) (fun x => approach l (t - f x) • g x)
      (((continuous_approach l).comp (continuous_const.sub hf)).smul hg) ?_ ?_
    · intro x hx
      by_cases h : f x < t
      · rw [hs x hx h,smul_zero]
      · rw [approach_zero _ (sub_nonpos.mpr (le_of_not_gt h)),zero_smul]
    · intro i y hy
      unfold F
      rw [ha i y hy,smul_mul_assoc]
  simp_rw [he]
  let S := fun i => {y | f ((c i).symm y) < t}
  let W := fun j : P.Index => fun y => P.weight j ((c (P.chart j)).symm y)
  change Tendsto
    (fun l => ∑ j : P.Index, ∫ y in (c (P.chart j)).target, W j y • F l (P.chart j) y)
    atTop (𝓝 (∑ j : P.Index, ∫ y in (c (P.chart j)).target,
      W j y • (S (P.chart j)).indicator (a (P.chart j)) y))
  apply tendsto_finsetSum
  intro j _
  let i := P.chart j
  have hc : ContinuousOn (a i) (c i).target :=
    ((hg.comp_continuousOn (c i).continuousOn_symm).mul (hvol i)).congr
      (fun y hy => ha i y hy)
  have hint := chart_weight_integrable volume (c i) (a i)
    (hc.locallyIntegrableOn (c i).open_target.measurableSet)
    (P.weight j) (P.weight j).property.continuous (P.compact j) (P.subordinate j)
  have hm := (hf.comp_continuousOn (c i).continuousOn_symm).aemeasurable
    (μ := volume) (c i).open_target.measurableSet
  have hlim := approach_integral hm hint t
  rw [indicator_smul] at hlim
  apply hlim.congr'
  filter_upwards with l
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  exact smul_comm _ _ (a i y)

end Boundary
end DivisorNeighborhoods.Kahler

