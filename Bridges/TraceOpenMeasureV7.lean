module

public import Bridges.ChartMeasure

/-!
# The real integration atlas and volume tests on Ω

Restrict the given real charts, including those in the maximal atlas.
The Jacobian of each transition is unchanged. Extend a compact test
function by zero to apply the ambient integration rule even when the
boundary of Ω has positive measure.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.OnOpen
open Set Filter Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory ANNS.OrientedAtlasIntegral

variable {X : Type} [TopologicalSpace X] {r : ℕ} {I : Type}
    {Ω : TopologicalSpace.Opens X} (hΩ : Nonempty Ω)
local notation "Box" => ANNS.BoxFormStokes.Model

def realCharts (c : I → OpenPartialHomeomorph X (Box r)) (i : I) :=
  (c i).subtypeRestr hΩ

variable {c : I → OpenPartialHomeomorph X (Box r)}

theorem real_inverse (i : I) {y : Box r} (hy : y ∈ (realCharts hΩ c i).target) :
    ((realCharts hΩ c i).symm y).val = (c i).symm y :=
  (c i).subtypeRestr_symm_apply hΩ hy

theorem target_iff (i : I) (y : Box r) :
    y ∈ (realCharts hΩ c i).target ↔ y ∈ (c i).target ∧ (c i).symm y ∈ Ω := by
  constructor
  · intro hy
    exact ⟨hy.1,real_inverse hΩ i hy ▸ ((realCharts hΩ c i).symm y).property⟩
  · rintro ⟨hy,ho⟩
    let x : Ω := ⟨(c i).symm y,ho⟩
    have hx := (c i).map_subtype_source hΩ (x := x) ((c i).map_target hy)
    rwa [show x.val = (c i).symm y from rfl,(c i).right_inv hy] at hx

private theorem restricted_transition (a b : OpenPartialHomeomorph X (Box r))
    (ha : a.symm.trans b ∈ contDiffGroupoid ∞ 𝓘(ℝ,Box r)) :
    (a.subtypeRestr hΩ).symm.trans (b.subtypeRestr hΩ) ∈ contDiffGroupoid ∞ 𝓘(ℝ,Box r) :=
  (contDiffGroupoid ∞ 𝓘(ℝ,Box r)).mem_of_eqOnSource
    (closedUnderRestriction' ha (a.isOpen_inter_preimage_symm Ω.isOpen))
    (a.subtypeRestr_symm_trans_subtypeRestr hΩ b)

theorem oriented [ChartedSpace (Box r) X] (C : OrientedCover c) :
    OrientedCover (realCharts hΩ c) := by
  refine ⟨?_,?_,?_⟩
  · intro i e he
    obtain ⟨x,rfl⟩ := TopologicalSpace.Opens.chart_eq hΩ he
    have ht := (C.smooth i) _ (chart_mem_atlas (Box r) x.val)
    exact ⟨restricted_transition hΩ _ _ ht.1,restricted_transition hΩ _ _ ht.2⟩
  · intro x
    obtain ⟨i,hi⟩ := C.covers x.val
    exact ⟨i,by rwa [realCharts,OpenPartialHomeomorph.subtypeRestr_source]⟩
  · intro i j y hy
    let d := realCharts hΩ c
    have he : ⇑((d i).symm.trans (d j)) =ᶠ[𝓝 y] ⇑((c i).symm.trans (c j)) := by
      filter_upwards [(d i).open_target.eventually_mem hy.1] with z hz
      exact congrArg (c j) (real_inverse hΩ i hz)
    have hs : ((d i).symm y).val ∈ (c j).source := hy.2.2
    rw [real_inverse hΩ i hy.1] at hs
    rw [he.fderiv_eq]
    exact C.positive i j y ⟨hy.1.1,hs⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    {μ : Measure X} {v : I → Box r → ℂ}

/-- Local integration for the comap uses the very same density on each
restricted target. No measure on the open set needs to be chosen. -/
theorem restrict_tests (hv : VolumeCharts c volume μ v) :
    VolumeCharts (realCharts hΩ c) volume (μ.comap (Subtype.val : Ω → X)) v := by
  classical
  intro i u hu hk hs
  let f (x : X) := if h : x ∈ Ω then u ⟨x,h⟩ else 0
  have hf (x : Ω) : f x.val = u x := dite_eq_left x.property
  have hc : IsCompact (Subtype.val '' tsupport u : Set X) := hk.image continuous_subtypeVal
  have ht : tsupport f ⊆ (Subtype.val '' tsupport u : Set X) := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    change f x ≠ 0 at hx
    by_cases h : x ∈ Ω
    · exact ⟨⟨x,h⟩,subset_tsupport u (show u ⟨x,h⟩ ≠ 0 by simpa [f,h] using hx),rfl⟩
    · exact (hx (dite_eq_right h)).elim
  have hf' : Continuous f := by
    have h₀ : ContinuousOn f (Ω : Set X) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hu.congr fun x => (hf x).symm
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ Ω
    · exact h₀.continuousAt (Ω.isOpen.mem_nhds h)
    · have hx : x ∉ tsupport f := fun ht' => by
        obtain ⟨y,_,rfl⟩ := ht ht'
        exact h y.property
      exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm
  have hsi : tsupport f ⊆ (c i).source := by
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := ht hx
    exact (hs hy).2
  have hi : (Ω : Set X).indicator f = f := by
    funext x
    by_cases h : x ∈ Ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      exact (show f x = 0 from dite_eq_right h).symm
  have hfu : (∫ x, f x ∂μ) = ∫ x, u x ∂μ.comap (Subtype.val : Ω → X) := by
    rw [← hi,integral_indicator Ω.isOpen.measurableSet,← integral_subtype_comap Ω.isOpen.measurableSet]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall hf)
  let d := realCharts hΩ c i
  rw [← hfu,hv i f hf' (hc.of_isClosed_subset (isClosed_tsupport _) ht) hsi,
    ← integral_indicator (c i).open_target.measurableSet,← integral_indicator d.open_target.measurableSet]
  apply MeasureTheory.integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ d.target
  · rw [indicator_of_mem hy.1,indicator_of_mem hy,← real_inverse hΩ i hy,hf]
  · rw [indicator_of_notMem hy]
    by_cases hy' : y ∈ (c i).target
    · have ho : (c i).symm y ∉ Ω := fun h => hy ((target_iff hΩ i y).mpr ⟨hy',h⟩)
      rw [indicator_of_mem hy',show f ((c i).symm y) = 0 from dite_eq_right ho,zero_mul]
    · exact indicator_of_notMem hy' _

end DivisorNeighborhoods.Trace.OnOpen
