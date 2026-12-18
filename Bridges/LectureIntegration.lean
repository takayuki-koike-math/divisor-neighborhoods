module

public import Bridges.LectureBorel

/-!
# Integration in an arbitrary complex chart

Let S be a Borel subset of one chart of the open region. We compare
the two measures restricted to S and its chart image, and deduce the
positive integral, the real integral and integrability separately.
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

variable [BorelSpace P]

omit [MeasurableSpace P] [BorelSpace P] in
theorem image_subset (hi : ∀ x ∈ s, p x ∈ c.source) :
    (c ∘ p) '' s ⊆ (onDomain hp c).target :=
  image_subset_iff.mpr fun x hx => (onDomain hp c).map_source ((onDomain_source hp).mpr (hi x hx))

include hp in
theorem image_borel (hs : MeasurableSet s) (hi : ∀ x ∈ s, p x ∈ c.source) :
    MeasurableSet ((c ∘ p) '' s) :=
  PositiveDensity.image_measurable (c := fun _ : Unit => onDomain hp c) () hs
    (fun x hx => (onDomain_source hp).mpr (hi x hx))

/-- No boundedness of the metric matrix on the full chart is needed. -/
theorem restrict_image (hv : VolumeLaw (p := p) a ν) (hc : A.Admits ⟨n,c⟩)
    (hs : MeasurableSet s) (hi : ∀ x ∈ s, p x ∈ c.source) :
    ν.restrict s =
      ((volume.restrict ((c ∘ p) '' s)).withDensity
        (fun z => ENNReal.ofReal (volumeDensity a c z).re)).map (onDomain hp c).symm := by
  let d := onDomain hp c
  let r := fun z => ENNReal.ofReal (volumeDensity a c z).re
  have hm := image_borel hp hs hi
  have hg : AEMeasurable d.symm ((volume.restrict ((c ∘ p) '' s)).withDensity r) :=
    ((d.continuousOn_symm.mono (image_subset hp hi)).aemeasurable hm).mono_ac
      (withDensity_absolutelyContinuous _ _)
  ext t ht
  have he : d.symm ⁻¹' t ∩ (c ∘ p) '' s = (c ∘ p) '' (t ∩ s) := by
    ext z
    constructor
    · rintro ⟨hz,x,hx,rfl⟩
      have hx' : x ∈ d.source := (onDomain_source hp).mpr (hi x hx)
      exact ⟨x,⟨show x ∈ t from (d.left_inv hx') ▸ (show d.symm (d x) ∈ t from hz),hx⟩,rfl⟩
    · rintro ⟨x,⟨ht,hx⟩,rfl⟩
      refine ⟨?_,x,hx,rfl⟩
      change d.symm (d x) ∈ t
      rwa [d.left_inv ((onDomain_source hp).mpr (hi x hx))]
  rw [Measure.restrict_apply ht,hv c hc _ (ht.inter hs) (fun x hx => hi x hx.2),
    Measure.map_apply_of_aemeasurable hg ht,withDensity_apply',Measure.restrict_restrict' hm,he]

variable {f : P → ℝ} {g : H n → ℝ}

include hp in
theorem integrate_in_chart (hv : VolumeLaw (p := p) a ν) (hc : A.Admits ⟨n,c⟩)
    (hs : MeasurableSet s) (hi : ∀ x ∈ s, p x ∈ c.source) (hf : Measurable f)
    (he : ∀ x ∈ s, (volumeDensity a c (c (p x))).re * f x = g (c (p x))) :
    (∫⁻ x in s, ENNReal.ofReal (f x) ∂ν) =
      (∫⁻ z in (c ∘ p) '' s, ENNReal.ofReal (g z)) ∧
      (IntegrableOn f s ν ↔ IntegrableOn g ((c ∘ p) '' s)) ∧
      (∫ x in s, f x ∂ν) = ∫ z in (c ∘ p) '' s, g z := by
  let d := onDomain hp c
  let r := fun z => ENNReal.ofReal (volumeDensity a c z).re
  let I := (c ∘ p) '' s
  have hm := image_borel hp hs hi
  have hI := image_subset hp hi
  have hI' : I ⊆ c.target := fun _ hz => (hI hz).1
  have hi' := (d.continuousOn_symm.mono hI).aemeasurable (μ := volume) hm
  have hr : AEMeasurable r (volume.restrict I) :=
    ((Complex.continuous_re.comp_continuousOn ((volumeDensity_cont a hc).mono hI')).aemeasurable
      hm).ennreal_ofReal
  have hlt : ∀ᵐ z ∂volume.restrict I, r z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have ha : AEMeasurable d.symm ((volume.restrict I).withDensity r) :=
    hi'.mono_ac (withDensity_absolutelyContinuous _ _)
  have he' : EqOn (fun z => (volumeDensity a c z).re * f (d.symm z)) g I := by
    rintro _ ⟨x,hx,rfl⟩
    change (volumeDensity a c (c (p x))).re * f (d.symm (d x)) = _
    rw [d.left_inv ((onDomain_source hp).mpr (hi _ hx))]
    exact he x hx
  have hp' (z : H n) (hz : z ∈ I) : 0 ≤ (volumeDensity a c z).re :=
    (Complex.pos_iff.mp (volumeDensity_pos a hc (hI' hz))).1.le
  have ht : EqOn (fun z => (r z).toReal • (f ∘ d.symm) z) g I := by
    intro z hz
    dsimp only [r,Function.comp_apply]
    rw [ENNReal.toReal_ofReal (hp' z hz),smul_eq_mul]
    exact he' hz
  unfold IntegrableOn
  rw [restrict_image hp a hv hc hs hi]
  refine ⟨?_,?_,?_⟩
  · erw [lintegral_map' hf.ennreal_ofReal.aemeasurable ha,
      lintegral_withDensity_eq_lintegral_mul₀ hr (hf.ennreal_ofReal.comp_aemeasurable hi')]
    apply setLIntegral_congr_fun hm
    intro z hz
    change ENNReal.ofReal (volumeDensity a c z).re * ENNReal.ofReal (f (d.symm z)) = _
    rw [← ENNReal.ofReal_mul (hp' z hz)]
    exact congrArg ENNReal.ofReal (he' hz)
  · erw [integrable_map_measure hf.aestronglyMeasurable ha,
      integrable_withDensity_iff_integrable_smul₀' hr hlt]
    exact integrableOn_congr_fun ht hm
  · erw [integral_map ha hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hr hlt]
    exact setIntegral_congr_fun hm ht

end DivisorNeighborhoods.Lecture
