module

public import Bridges.LectureMeasure

/-!
# Borel chart formula for the Kähler measure

The test identity implies equality of the restricted measures on each
chart. This also gives a characterization using only the volumes of
Borel sets written in the original atlas.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ManifoldExteriorDerivative Atlas.Pure
open Exterior Kahler Filter Set Complex
open scoped ContDiff Manifold ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory PositiveDensity
open scoped ENNReal

variable {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Nonempty P]
    {p : P → X} (hp : Topology.IsOpenEmbedding p) {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {c : OpenPartialHomeomorph X (H n)}
    [MeasurableSpace P] {ν : Measure P} {s : Set P}

/-- Borel sets in a single chart. The right side involves only the
metric matrix in this chart and Lebesgue measure on ℂⁿ. -/
def VolumeLaw (ν : Measure P) : Prop :=
  ∀ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ → ∀ s : Set P,
    MeasurableSet s → (∀ x ∈ s, p x ∈ c.source) →
      ν s = ∫⁻ z in (c ∘ p) '' s, ENNReal.ofReal (volumeDensity a c z).re

theorem volumeDensity_cont (hc : A.Admits ⟨n,c⟩) :
    ContinuousOn (volumeDensity a c) c.target := by
  have hA : ContinuousOn (h.matrixIn a.val c) c.target := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i j
    change Continuous (domRestrict c.target (fun z => h.matrixIn a.val c z i j))
    apply continuousOn_iff_continuous_domRestrict.mp
    intro z hz
    exact (a.property.2 c hc z hz i j).continuousAt.continuousWithinAt
  have hdet := (continuous_id (X := OneOne.Mat n)).matrix_det
  exact continuousOn_const.mul (hdet.comp_continuousOn hA)

def localMass (c : OpenPartialHomeomorph X (H n)) : Measure P :=
  localMeasure (fun _ : Unit => onDomain hp c) volume (fun _ => volumeDensity a c) ()

variable [BorelSpace P]

theorem localMass_integral (hc : A.Admits ⟨n,c⟩)
    {f : P → ℂ} (hf : Measurable f) :
    (∫ x, f x ∂localMass hp a c) =
    ∫ z in (onDomain hp c).target, f ((onDomain hp c).symm z) * volumeDensity a c z := by
  let d := onDomain hp c
  have hcont := (volumeDensity_cont a hc).mono (show d.target ⊆ c.target from fun _ h => h.1)
  have hm := (Complex.continuous_re.comp_continuousOn hcont).aemeasurable
    (μ := volume) d.open_target.measurableSet
  rw [localMass,localMeasure,integral_map (ae_inverse
    (μ := volume) (c := fun _ : Unit => onDomain hp c) (v := fun _ => volumeDensity a c) ())
    hf.aestronglyMeasurable,weight]
  erw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun d.open_target.measurableSet
  intro z hz
  have hpos := Complex.pos_iff.mp (volumeDensity_pos a hc hz.1)
  have hr : ((volumeDensity a c z).re : ℂ) = volumeDensity a c z := Complex.ext rfl hpos.2
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal hpos.1.le,Complex.real_smul,hr,mul_comm]

theorem localMass_apply (hs : MeasurableSet s) (hi : s ⊆ (onDomain hp c).source) :
    localMass hp a c s = ∫⁻ z in (c ∘ p) '' s, ENNReal.ofReal (volumeDensity a c z).re :=
  local_apply (c := fun _ : Unit => onDomain hp c) (v := fun _ => volumeDensity a c) () hs hi

variable [T2Space X] [SigmaCompactSpace X]

theorem restrict_chart (hn : 1 ≤ n) (hv : IsVolume a p ν) (hc : A.Admits ⟨n,c⟩) :
    ν.restrict (onDomain hp c).source = (localMass hp a c).restrict (onDomain hp c).source := by
  let := h.charted
  have : T2Space P := hp.isEmbedding.t2Space
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  have : SecondCountableTopology P := hp.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : LocallyCompactSpace P := hp.locallyCompactSpace
  have hs := in_coordinates hp a hn hv
  obtain ⟨_,_,hv⟩ := hv
  have := hv.1
  have := hv.2.1
  apply restrict_of_complex_tests (onDomain hp c).open_source
  intro f hf hk hsub
  rw [hs c hc f hf hk hsub,localMass_integral hp a hc hf.measurable]

include hp in
theorem volume_law (hn : 1 ≤ n) (hv : IsVolume a p ν) : VolumeLaw (p := p) a ν := by
  intro c hc s hs hsub
  have hi : s ⊆ (onDomain hp c).source := fun x hx => (onDomain_source hp).mpr (hsub x hx)
  have he := congrArg (fun ρ : Measure P => ρ s) (restrict_chart hp a hn hv hc)
  simp only [Measure.restrict_apply hs,inter_eq_self_of_subset_left hi] at he
  exact he.trans (localMass_apply hp a hs hi)

omit [T2Space X] [SigmaCompactSpace X] in
theorem tests_of_law (hv : VolumeLaw (p := p) a ν) : InCoordinates hp a ν := by
  intro c hc f hf _ hsub
  let d := onDomain hp c
  have he : ν.restrict d.source = (localMass hp a c).restrict d.source := by
    ext t ht
    have hm := ht.inter d.open_source.measurableSet
    rw [Measure.restrict_apply ht,Measure.restrict_apply ht,
      hv c hc _ hm (fun _ h => (onDomain_source hp).mp h.2),
      localMass_apply hp a hm inter_subset_right]
  have hz : ∀ x ∉ d.source, f x = 0 :=
    fun _ hx => by_contra fun h => hx (hsub (subset_tsupport f h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,localMass_integral hp a hc hf.measurable]

include hp in
theorem volume_iff_law (ha : a.Kahler) (hn : 1 ≤ n)
    {K : Set X} (hK : IsCompact K) (hi : ∀ x, p x ∈ K) :
    IsVolume a p ν ↔ VolumeLaw (p := p) a ν :=
  ⟨volume_law hp a hn, fun hv =>
    (volume_iff_coordinates hp a ha hn hK hi).mpr (tests_of_law hp a hv)⟩

end DivisorNeighborhoods.Lecture
