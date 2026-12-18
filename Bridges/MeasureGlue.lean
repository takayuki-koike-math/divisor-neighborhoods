module

public import Bridges.ChartMeasure
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Finite gluing of chart measures

Use the change-of-variables argument of ANNS Chapter I, here for the
density of a top form. Compactness of the entire punctured manifold is
not required. The cover can use any finite number of relatively compact
coordinate neighborhoods in the ambient manifold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open MeasureTheory Set Filter ANNS.OrientedAtlasIntegral
open scoped ContDiff Manifold ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {X E A : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] {c : A → OpenPartialHomeomorph X E}


section Glue
variable {U : A → Set X} {m : A → Measure X}

omit [TopologicalSpace X] [BorelSpace X] in
/-- Extend on one chart and retain the old measure on its complement.
The statement along the induction also records all the local restrictions. -/
theorem glue_finite (hU : ∀ i, MeasurableSet (U i)) (hfin : ∀ i, IsFiniteMeasure (m i))
    (hag : ∀ i j s, MeasurableSet s → s ⊆ U i → s ⊆ U j → m i s = m j s)
    (S : Finset A) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧
      ∀ i ∈ S, ∀ s, MeasurableSet s → s ⊆ U i → ν s = m i s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,inferInstance,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨ν,hν,hm⟩ := ih
    let := hfin i
    refine ⟨(m i).restrict (U i) + ν.restrict (U i)ᶜ, inferInstance, ?_⟩
    intro j hj s hs hj'
    rw [add_apply,Measure.restrict_apply hs,Measure.restrict_apply hs]
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [inter_eq_self_of_subset_left hj',show s ∩ (U j)ᶜ = ∅ by
        exact eq_empty_of_forall_notMem fun x hx => hx.2 (hj' hx.1),measure_empty,add_zero]
    · rw [hag i j _ (hs.inter (hU i)) inter_subset_right (inter_subset_left.trans hj'),
        hm j h _ (hs.inter (hU i).compl) (inter_subset_left.trans hj')]
      exact measure_inter_add_sdiff _ (hU i)

end Glue

/-- The chart coordinates of a smooth volume form. -/
structure PositiveDensity (c : A → OpenPartialHomeomorph X E)
    (μ : Measure E) (v : A → E → ℂ) : Prop where
  cont : ∀ i, ContinuousOn (v i) (c i).target
  real : ∀ i y, y ∈ (c i).target → (v i y).im = 0
  pos : ∀ i y, y ∈ (c i).target → 0 < (v i y).re
  integrable : ∀ i, IntegrableOn (fun y => (v i y).re) (c i).target μ
  compatible : Compatible c v

namespace PositiveDensity
variable {v : A → E → ℂ} (h : PositiveDensity c μ v) (i : A)

def weight (c : A → OpenPartialHomeomorph X E) (μ : Measure E) (v : A → E → ℂ) (i : A) :=
  (μ.restrict (c i).target).withDensity (fun y => ENNReal.ofReal (v i y).re)

def localMeasure (c : A → OpenPartialHomeomorph X E) (μ : Measure E) (v : A → E → ℂ) (i : A) :=
  (weight c μ v i).map (c i).symm

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] [NormedSpace ℝ E] in
theorem ae_inverse : AEMeasurable (c i).symm (weight c μ v i) :=
  ((c i).continuousOn_symm.aemeasurable (c i).open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] [NormedSpace ℝ E] in
theorem image_measurable {s : Set X} (hs : MeasurableSet s) (hi : s ⊆ (c i).source) :
    MeasurableSet (c i '' s) := by
  let T := (c i).target
  have hm := (continuousOn_iff_continuous_domRestrict.mp (c i).continuousOn_symm).measurable
  have hp := (MeasurableEmbedding.subtypeVal (c i).open_target.measurableSet).measurableSet_image'
    (hm hs)
  change MeasurableSet ((Subtype.val : T → E) '' ((Subtype.val : T → E) ⁻¹' ((c i).symm ⁻¹' s))) at hp
  rw [image_preimage_eq_inter_range,Subtype.range_val,inter_comm] at hp
  rwa [(c i).image_eq_target_inter_inv_preimage hi]

theorem local_apply {s : Set X} (hs : MeasurableSet s) (hi : s ⊆ (c i).source) :
    localMeasure c μ v i s = ∫⁻ y in c i '' s, ENNReal.ofReal (v i y).re ∂μ := by
  rw [localMeasure,Measure.map_apply_of_aemeasurable (ae_inverse i) hs,weight,
    withDensity_apply',Measure.restrict_restrict' (c i).open_target.measurableSet,
    (c i).image_eq_target_inter_inv_preimage hi,inter_comm]

omit [BorelSpace X] [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
include h in
theorem finite : IsFiniteMeasure (localMeasure c μ v i) := by
  have hfin : IsFiniteMeasure (weight c μ v i) := by
    constructor
    rw [weight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono ?_) (h.integrable i).hasFiniteIntegral
    intro x
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact Measure.isFiniteMeasure_map _ _

variable [ChartedSpace E X]

include h in
theorem overlap (C : OrientedCover c) (i j : A) (s : Set X) (hs : MeasurableSet s)
    (hi : s ⊆ (c i).source) (hj : s ⊆ (c j).source) :
    localMeasure c μ v i s = localMeasure c μ v j s := by
  let φ := (c i).symm.trans (c j)
  have hm := image_measurable i hs hi
  have ht : c i '' s ⊆ φ.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(c i).map_source (hi hx),show (c i).symm (c i x) ∈ (c j).source by
      rw [(c i).left_inv (hi hx)]; exact hj hx⟩
  have he : φ '' (c i '' s) = c j '' s := by
    rw [image_image]
    exact image_congr fun x hx => congrArg (c j) ((c i).left_inv (hi hx))
  have hφ := ANNS.SmoothChartLocalLp.transition_smooth (c i) (c j) (C.smooth i) (C.smooth j)
  have hf : ∀ x ∈ c i '' s, HasFDerivWithinAt φ (fderiv ℝ φ x) (c i '' s) x :=
    fun _ hx => ((hφ.contDiffAt (φ.open_source.mem_nhds (ht hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [local_apply i hs hi,local_apply j hs hj,← he,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hm hf (φ.injOn.mono ht)]
  apply setLIntegral_congr_fun hm
  intro y hy
  dsimp only
  have hpos : 0 < (fderiv ℝ φ y).det := C.positive _ _ _ (ht hy)
  rw [abs_of_pos hpos,← ENNReal.ofReal_mul hpos.le,h.compatible i j y (ht hy)]
  simp [φ,Complex.real_smul]

end PositiveDensity
end DivisorNeighborhoods.Kahler
