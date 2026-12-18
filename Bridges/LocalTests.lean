module

public import Bridges.UniqueVolume

/-!
# Determination of a positive measure by local tests

Given a finite measure positive on open sets, impose the test formula
on a second measure without any finiteness or regularity assumption.
A nonnegative compact cutoff having positive integral against the first
measure is integrable against the second as well. The two weighted
measures are finite and can be compared by real compactly supported tests.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxHeartbeats 1000000

variable {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
    {ν ρ : Measure P} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] {U : Set P}

omit [TopologicalSpace P] [BorelSpace P] [T2Space P] [LocallyCompactSpace P]
    [SecondCountableTopology P] in
private theorem bounded_weight {μ : Measure P} {w : P → ℝ} (hw : Integrable w μ) :
    IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (w x))) := by
  apply isFiniteMeasure_withDensity
  refine (lt_of_le_of_lt (lintegral_mono ?_) hw.hasFiniteIntegral).ne
  intro x
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Local Riesz uniqueness for an arbitrary candidate measure. -/
theorem restrict_of_tests (hU : IsOpen U)
    (h : ∀ f : P → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, f x ∂ν) = ∫ x, f x ∂ρ) :
    ν.restrict U = ρ.restrict U := by
  have : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  have hs : IsSigmaCompact U := by
    simpa only [Subtype.range_val] using
      isSigmaCompact_range (show Continuous (Subtype.val : U → P) from continuous_subtypeVal)
  obtain ⟨K,hK,he⟩ := hs
  rw [← he,Measure.restrict_iUnion_congr]
  intro j
  rcases (K j).eq_empty_or_nonempty with h₀|⟨x,hx⟩
  · rw [h₀,Measure.restrict_empty,Measure.restrict_empty]
  obtain ⟨w,hw,hk,hwU,hone,hn⟩ := chart_weight (hK j) hU (he ▸ subset_iUnion K j)
  have hwν := hw.integrable_of_hasCompactSupport hk (μ := ν)
  have hwρ : Integrable w ρ := by
    have hp := integral_pos_of_integrable_nonneg_ne_zero hw hwν hn
      ((hone x hx).trans_ne one_ne_zero)
    rw [h w hw hk hwU] at hp
    exact of_not_not fun h' => hp.ne' (integral_undef h')
  let r : P → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  have : IsFiniteMeasure (ν.withDensity r) := bounded_weight hwν
  have : IsFiniteMeasure (ρ.withDensity r) := bounded_weight hwρ
  have eq : ν.withDensity r = ρ.withDensity r := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)]
    exact h (fun x => w x * f x) (hw.mul f.continuous) hk.mul_right
      (tsupport_mul_subset_left.trans hwU)
  have hk' := (hK j).measurableSet
  have res (μ : Measure P) : (μ.withDensity r).restrict (K j) = μ.restrict (K j) := by
    rw [restrict_withDensity hk']
    apply Eq.trans _ withDensity_one
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hk'] with z hz
    simp [r,hone z hz]
  rw [← res ν,← res ρ,eq]

theorem restrict_of_complex_tests (hU : IsOpen U)
    (h : ∀ f : P → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, f x ∂ν) = ∫ x, f x ∂ρ) :
    ν.restrict U = ρ.restrict U := by
  apply restrict_of_tests hU
  intro f hc hk hs
  let g : P → ℂ := fun x => f x
  have hfg : tsupport g ⊆ tsupport f := closure_mono fun x hx hz => hx (by simp [g,hz])
  have he := h g (Complex.continuous_ofReal.comp hc)
    (hk.of_isClosed_subset (isClosed_tsupport g) hfg) (hfg.trans hs)
  apply Complex.ofReal_injective
  exact (integral_ofReal (𝕜 := ℂ) (μ := ν) (f := f)).symm.trans
    (he.trans (integral_ofReal (𝕜 := ℂ) (μ := ρ) (f := f)))

omit [BorelSpace P] [LocallyCompactSpace P] [T2Space P] [IsFiniteMeasure ν]
    [ν.IsOpenPosMeasure] in
theorem eq_of_local_restrict (h : ∀ x : P, ∃ s ∈ 𝓝 x, ν.restrict s = ρ.restrict s) : ν = ρ := by
  choose s hs he using h
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.countable_cover_nhds hs
  let : Countable ↥D := hD.to_subtype
  have hu : (⋃ i : D, s i.val) = univ := by simpa only [iUnion_subtype] using hd
  have hres : ν.restrict (⋃ i : D, s i.val) = ρ.restrict (⋃ i : D, s i.val) :=
    Measure.restrict_iUnion_congr.mpr fun _ => he _
  simpa only [hu,Measure.restrict_univ] using hres

end DivisorNeighborhoods.Kahler
