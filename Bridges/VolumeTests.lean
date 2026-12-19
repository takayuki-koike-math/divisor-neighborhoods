module

public import Bridges.CrossCharts
public import Bridges.ChartMeasure

/-!
# Orientation determined by a positive measure

Test the chart formula with a nonnegative continuous function supported
where the real coefficient is negative. The coordinate integral is then
strictly negative by continuity and the full support of Lebesgue measure.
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

theorem chart_weight [T2Space X] [LocallyCompactSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U) :
    ∃ w : X → ℝ, Continuous w ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      (∀ x ∈ K, w x = 1) ∧ ∀ x, 0 ≤ w x := by
  obtain ⟨T,ht,hi,hu⟩ := exists_compact_between hK hU hsub
  obtain ⟨f,hf,hz,hc,hn⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hi)
  refine ⟨f,f.continuous,hc,?_,fun _ h => hf h,fun x => (hn x).1⟩
  refine (closure_minimal ?_ ht.isClosed).trans hu
  intro x hx
  exact interior_subset (by_contra fun h => hx (hz h))

variable [MeasurableSpace X] [T2Space X] [LocallyCompactSpace X]
    {ν : Measure X} {v : A → Box n → ℂ}

theorem VolumeCharts.nonneg (hv : VolumeCharts c volume ν v)
    (hc : ∀ i, ContinuousOn (v i) (c i).target)
    (i : A) {y : Box n} (hy : y ∈ (c i).target) : 0 ≤ (v i y).re := by
  by_contra! hneg
  let x := (c i).symm y
  let S := (c i).target ∩ (fun z => (v i z).re) ⁻¹' Iio 0
  have ho : IsOpen S := (Complex.continuous_re.comp_continuousOn
    (hc i)).isOpen_inter_preimage (c i).open_target isOpen_Iio
  let W := (c i).source ∩ c i ⁻¹' S
  have hw : IsOpen W := (c i).continuousOn.isOpen_inter_preimage (c i).open_source ho
  have hx : x ∈ W := ⟨(c i).map_target hy,by
    rw [mem_preimage,show (c i) x = y from (c i).right_inv hy]
    exact ⟨hy,hneg⟩⟩
  obtain ⟨w,hwc,hwk,hws,hwx,hwn⟩ := chart_weight isCompact_singleton hw (singleton_subset_iff.mpr hx)
  have hs : tsupport w ⊆ (c i).source := hws.trans inter_subset_left
  let f : X → ℂ := fun x => w x
  have hf : tsupport f ⊆ tsupport w := closure_mono fun _ h he => h (by simp [f,he])
  have he := hv i f (Complex.continuous_ofReal.comp hwc)
    (hwk.of_isClosed_subset (isClosed_tsupport f) hf) (hf.trans hs)
  change (∫ x, (w x : ℂ) ∂ν) = _ at he
  have hr : (∫ x, (w x : ℂ) ∂ν) = Complex.ofReal (∫ x, w x ∂ν) :=
    integral_ofReal (𝕜 := ℂ) (μ := ν) (f := w)
  rw [hr] at he
  have hi := chart_weight_integrable volume (c i) (v i)
    ((hc i).locallyIntegrableOn (c i).open_target.measurableSet) w hwc hwk hs
  let g := fun z => (w ((c i).symm z) • v i z).re
  have hn : 0 ≤ᵐ[volume.restrict (c i).target] -g := by
    filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with z hz
    change 0 ≤ -((w ((c i).symm z) • v i z).re)
    apply neg_nonneg.mpr
    by_cases hz' : w ((c i).symm z) = 0
    · simp [hz']
    have hn : (c i) ((c i).symm z) ∈ S := (hws (subset_tsupport w hz')).2
    rw [(c i).right_inv hz] at hn
    rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hwn _) (le_of_lt hn.2)
  have hi' : (∫ z in (c i).target, (w ((c i).symm z) • v i z).re) =
      (∫ z in (c i).target, w ((c i).symm z) • v i z).re := integral_re hi
  have hi0 : 0 ≤ ∫ z in (c i).target, g z := by
    unfold g
    rw [hi']
    simp only [Complex.real_smul]
    unfold f at he
    rw [← he,Complex.ofReal_re]
    exact integral_nonneg hwn
  have hz : ∫ z in (c i).target, (-g) z = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [Pi.neg_def,integral_neg]
    exact neg_nonpos.mpr hi0
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi.re.neg).mp hz
  have hgc : ContinuousOn g (c i).target :=
    Complex.continuous_re.comp_continuousOn ((hwc.comp_continuousOn
      (c i).continuousOn_symm).smul (hc i))
  have heq := Measure.eqOn_of_ae_eq ha hgc.neg continuousOn_const
    (by rw [(c i).open_target.interior_eq]; exact subset_closure) hy
  change -(w x • v i y).re = 0 at heq
  rw [hwx x rfl,one_smul,neg_eq_zero] at heq
  exact hneg.ne heq

end DivisorNeighborhoods.Kahler
