module

public import Bridges.MeasureGlue

/-!
# Positive chart volumes give the required measure

The real determinant law is used on overlaps, then positivity on open
sets and integration against compactly supported functions are proved
from the local formula.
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


namespace PositiveDensity
variable {v : A → E → ℂ} (h : PositiveDensity c μ v)
    {ν : Measure X}

/-- The restriction property resulting from finite gluing. -/
def Matches (c : A → OpenPartialHomeomorph X E) (μ : Measure E)
    (v : A → E → ℂ) (ν : Measure X) : Prop :=
  ∀ i s, MeasurableSet s → s ⊆ (c i).source → ν s = localMeasure c μ v i s

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
include h in
theorem chart_test (hm : Matches c μ v ν) : VolumeCharts c μ ν v := by
  intro i u hu _ hs
  have hz : ∀ x ∉ (c i).source, u x = 0 := by
    intro x hx
    by_contra hux
    exact hx (hs (subset_closure hux))
  have he : ν.restrict (c i).source = (localMeasure c μ v i).restrict (c i).source := by
    ext s hs
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs,
      hm i _ (hs.inter (c i).open_source.measurableSet) inter_subset_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,localMeasure,
    integral_map (ae_inverse i) hu.aestronglyMeasurable,weight]
  have hv := (Complex.continuous_re.comp_continuousOn (h.cont i)).aemeasurable
    (μ := μ) (c i).open_target.measurableSet
  erw [integral_withDensity_eq_integral_toReal_smul₀ hv.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro y hy
  have hv' : ((v i y).re : ℂ) = v i y := Complex.ext rfl (h.real i y hy).symm
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (h.pos i y hy).le,Complex.real_smul,hv',mul_comm]

variable [ChartedSpace E X]

include h in
theorem open_pos (C : OrientedCover c) (hm : Matches c μ v ν) : ν.IsOpenPosMeasure := by
  constructor
  rintro U hu ⟨x,hx⟩
  obtain ⟨i,hi⟩ := C.covers x
  let V := U ∩ (c i).source
  have ho : IsOpen V := hu.inter (c i).open_source
  have hv : V ⊆ (c i).source := inter_subset_right
  have him := (c i).isOpen_image_of_subset_source ho hv
  have hm' : 0 < μ (c i '' V) := him.measure_pos μ ⟨_,x,⟨hx,hi⟩,rfl⟩
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono (show V ⊆ U from inter_subset_left))
  rw [hm i V ho.measurableSet hv,local_apply i ho.measurableSet hv]
  have hs : c i '' V ⊆ (c i).target := image_subset_iff.mpr (fun _ hy => (c i).map_source (hv hy))
  have hme := ((Complex.continuous_re.comp_continuousOn (h.cont i)).mono hs).aemeasurable
    (μ := μ) him.measurableSet
  by_contra! hzero
  have he := (lintegral_eq_zero_iff' hme.ennreal_ofReal).mp (nonpos_iff_eq_zero.mp hzero)
  have : NeZero (μ.restrict (c i '' V)) :=
    ⟨fun h' => hm'.ne' (by rw [← Measure.restrict_apply_univ,h']; rfl)⟩
  obtain ⟨y,hy,hey⟩ := ((ae_restrict_mem (μ := μ) him.measurableSet).and he).exists
  exact (ENNReal.ofReal_pos.mpr (h.pos i y (hs hy))).ne' hey

include h in
theorem exists_measure [Fintype A] (C : OrientedCover c) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧ VolumeCharts c μ ν v := by
  obtain ⟨ν,hν,hc⟩ := glue_finite (fun i => (c i).open_source.measurableSet)
    (h.finite) (h.overlap C) Finset.univ
  have hm : Matches c μ v ν := fun i => hc i (Finset.mem_univ i)
  exact ⟨ν,hν,h.open_pos C hm,h.chart_test hm⟩

end PositiveDensity
end DivisorNeighborhoods.Kahler
