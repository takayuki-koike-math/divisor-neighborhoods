module

public import Bridges.LectureRealCharts
public import Bridges.LocalTests

/-!
# The Kähler measure in the ANNS atlas

Use the actual complex charts of the lecture atlas on the open region.
The measure of Lemma 4.2 is characterized by integration against ordinary
Lebesgue measure on ℂⁿ with density 2ⁿ det(A).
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

local notation "Box" => ANNS.BoxFormStokes.Model
variable {n k : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Nonempty P]
    {p : P → X} (hp : Topology.IsOpenEmbedding p) {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n}
    (T : Box k ≃L[ℝ] H n) {y : Box k}

open MeasureTheory ANNS.OrientedAtlasIntegral
variable {h} (a : Fundamental.Metric h)

/-- The determinant is that of the metric written in c. -/
def volumeDensity (c : OpenPartialHomeomorph X (H n)) (z : H n) : ℂ :=
  2^n * (h.matrixIn a.val c z).det

theorem volumeDensity_pos (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    0 < volumeDensity a c z :=
  mul_pos (pow_pos (by norm_num : (0:ℂ) < 2) n) (a.in_frame hc hz).det_pos

namespace RealChart

theorem pull_metric (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      let x := c.symm z
      pull (fderiv ℝ (between c (h.coord x)) z) (put (Ω.toBackground.coeff x x)) =
        put (NormalCoordinates.form (h.matrixIn a.val c) z) := by
  let := h.charted
  let := h.complex ∞
  let := h.real ∞
  intro Ω he x
  have ht : z ∈ (between c (h.coord x)).source := ⟨hz,h.mem x⟩
  have hs : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ X :=
    IsManifold.subset_maximalAtlas (h.mem_atlas.mpr hc)
  have hd : h.coord x ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ X :=
    IsManifold.chart_mem_maximalAtlas x
  have hh := coordinate_transition c (h.coord x) hs hd Ω.sectionForm ht
  have hs' : coordinate c Ω.sectionForm z = NormalCoordinates.form (h.matrixIn a.val c) z := by
    rw [he,coordinate_section a hc hz]
  rw [hs'] at hh
  rw [pull_put]
  exact congrArg put hh.symm

variable {T}

theorem density (ht : LebesgueFrame T) (i : Index A n)
    (hy : y ∈ (family hp T i).target) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      topIn p (family hp T) (volumeField Ω.toBackground p n) i y =
        volumeDensity a i.val (T y) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  let c := i.val
  let x := p ((chart hp T c).symm y)
  have hx : x = c.symm (T y) := point hp T hy
  have hz := visible hp T (c := c) hy
  let L := fderiv ℝ (between c (h.coord x)) (T y)
  have hω : pull L (put (Ω.toBackground.coeff x x)) =
      put (NormalCoordinates.form (h.matrixIn a.val c) (T y)) := by
    dsimp [L]
    rw [hx]
    exact pull_metric a i.property hz Ω he
  change part (k+1) (pull (fderiv ℝ (patch (H n) p (chart hp T c) x) y)
    (divided (put (Ω.toBackground.coeff x x)) n)) (BoxFormStokes.frame k) = _
  erw [patch_derivative hp h T i.property hy,← pull_comp,divided,map_smul,map_pow,hω,
    part_pull]
  exact ht.metric (h.matrixIn a.val c) (a.in_frame i.property hz)

end RealChart

variable [MeasurableSpace P] {ν : Measure P}

/-- A test supported in any one admitted chart. No atlas of real charts
or choice of smooth representative occurs in this condition. -/
def InCoordinates (ν : Measure P) : Prop :=
  ∀ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ → ∀ u : P → ℂ,
    Continuous u → HasCompactSupport u → tsupport u ⊆ (onDomain hp c).source →
      (∫ x, u x ∂ν) = ∫ z in (onDomain hp c).target,
        u ((onDomain hp c).symm z) * volumeDensity a c z

namespace RealChart

variable {T}

theorem tests (ht : LebesgueFrame T) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      (InCoordinates hp a ν ↔
        VolumeCharts (family hp T) volume ν
          (topIn p (family hp T (A := A)) (volumeField Ω.toBackground p n))) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  have eq (i : Index A n) (u : P → ℂ) :
      (∫ z in (onDomain hp i.val).target, u ((onDomain hp i.val).symm z) *
        volumeDensity a i.val z) =
      ∫ y in (family hp T i).target, u ((family hp T i).symm y) *
        topIn p (family hp T) (volumeField Ω.toBackground p n) i y := by
    rw [← ht.1.setIntegral_preimage_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => u ((onDomain hp i.val).symm z) * volumeDensity a i.val z),
      ← target hp T i.val]
    apply setIntegral_congr_fun (family hp T i).open_target.measurableSet
    intro y hy
    dsimp only
    rw [density hp a ht i hy Ω he]
    rfl
  constructor
  · intro hv i u hc hk hs
    rw [← eq]
    exact hv i.val i.property u hc hk (by rwa [← source hp T])
  · intro hv c hc u hu hk hs
    let i : Index A n := ⟨c,hc⟩
    exact (hv i u hu hk (by rwa [family,source])).trans (eq i u).symm

omit [MeasurableSpace P] in
theorem atlas_exists (ht : LebesgueFrame T) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      ∃ (_ : ChartedSpace (Box k) P) (_ : IsManifold 𝓘(ℝ,Box k) ∞ P)
        (_ : OrientedCover (family (A := A) hp T)),
        ∀ (i : Index A n) y, y ∈ (family hp T i).target →
          0 < (topIn p (family hp T) (volumeField Ω.toBackground p n) i y).re := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  let f := family hp T (A := A)
  have hc := covers hp h T
  let : ChartedSpace (Box k) P :=
    ⟨range f,fun x => f (hc x).choose,fun x => (hc x).choose_spec,fun _ => mem_range_self _⟩
  have hm : IsManifold 𝓘(ℝ,Box k) ∞ P := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (smooth_transition hp T i.property j.property).mono fun _ hy => hy.1
  have hs (i : Index A n) : f i ∈ IsManifold.maximalAtlas 𝓘(ℝ,Box k) ∞ P :=
    IsManifold.subset_maximalAtlas (show f i ∈ range f from mem_range_self i)
  have hv (i : Index A n) (y : Box k) (hy : y ∈ (f i).target) :
      0 < (topIn p f (volumeField Ω.toBackground p n) i y).re := by
    rw [density hp a ht i hy Ω he]
    exact (Complex.pos_iff.mp (volumeDensity_pos a i.property (visible hp T hy))).1
  exact ⟨inferInstance,hm,(domain hp h T).oriented hs hc hv,hv⟩

end RealChart

variable [T2Space X] [SigmaCompactSpace X] [BorelSpace P]

theorem in_coordinates (hn : 1 ≤ n) (hv : IsVolume a p ν) :
    InCoordinates hp a ν := by
  let := h.charted
  let := h.complex ∞
  have : T2Space P := hp.isEmbedding.t2Space
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  have : SecondCountableTopology P := hp.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : LocallyCompactSpace P := hp.locallyCompactSpace
  have : SigmaCompactSpace P := inferInstance
  let k := 2*n-1
  have hd : 2*n = k+1 := by dsimp [k]; omega
  obtain ⟨T,ht⟩ := lebesgue_frame hd
  obtain ⟨Ω,he,hv⟩ := hv
  obtain ⟨cs,hm,C,hq⟩ := RealChart.atlas_exists hp a ht Ω he
  have he' : 2 * Module.finrank ℂ (H n) = k+1 := by rw [dimension,hd]
  apply (RealChart.tests hp a ht Ω he).mpr
  have hh := hv.on_charts C (RealChart.domain hp h T) hp.continuous he'
  rw [dimension] at hh
  exact hh hq

theorem coordinate_unique (hn : 1 ≤ n) (hv : IsVolume a p ν)
    {ρ : Measure P} (hr : InCoordinates hp a ρ) : ρ = ν := by
  let := h.charted
  let := h.complex ∞
  have : T2Space P := hp.isEmbedding.t2Space
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  have : SecondCountableTopology P := hp.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : LocallyCompactSpace P := hp.locallyCompactSpace
  have hs := in_coordinates hp a hn hv
  obtain ⟨Ω,he,hv⟩ := hv
  have := hv.1
  have := hv.2.1
  symm
  apply eq_of_local_restrict
  intro x
  let c := h.coord (p x)
  have hc : A.Admits ⟨n,c⟩ := h.admitted _
  have hx : x ∈ (onDomain hp c).source := (onDomain_source hp).mpr (h.mem _)
  refine ⟨_,(onDomain hp c).open_source.mem_nhds hx,
    restrict_of_complex_tests (onDomain hp c).open_source ?_⟩
  intro f hcont hk hsub
  rw [hs c hc f hcont hk hsub,hr c hc f hcont hk hsub]

/-- On a relatively compact open region the chart tests alone suffice.
Finiteness and positivity on every open subset follow. -/
theorem volume_iff_coordinates (ha : a.Kahler) (hn : 1 ≤ n)
    {K : Set X} (hK : IsCompact K) (hi : ∀ x, p x ∈ K) :
    IsVolume a p ν ↔ InCoordinates hp a ν := by
  let := h.charted
  let := h.complex ∞
  constructor
  · exact in_coordinates hp a hn
  · intro hν
    obtain ⟨Ω,he⟩ := ((kahler_iff a).mp ha).realize
    obtain ⟨ρ,hρ⟩ := Ω.exists_volume (by rw [dimension]; exact hn) hp hK hi
    have hv : IsVolume a p ρ := ⟨Ω,he,hρ⟩
    rwa [coordinate_unique hp a hn hv hν]

end DivisorNeighborhoods.Lecture
