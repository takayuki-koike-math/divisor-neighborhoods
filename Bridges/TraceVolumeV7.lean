module

public import Bridges.TraceTransportV7
public import Bridges.LectureCovariant
public import Bridges.LectureBorel

/-!
# Kähler volume in the charts of (2.8)

Recover the matrix of the metric in a patch by polarization and evaluate
its top power in a Lebesgue frame. Transport the real atlas formula to
this chart and recover the restricted measure from compact tests.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL.Patch
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set MeasureTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Exterior Kahler Lecture
open Lelong DivisorCurrent Plurisubharmonic.Representation
open scoped Topology Manifold ContDiff ENNReal Classical ComplexOrder ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {n r : ℕ} {X : Type} [TopologicalSpace X] {P : Patch n X} {q : P.R.space}

/-- The complex chart on the ambient manifold induced by the local equation. -/
def complexChart (P : Patch n X) (q : P.R.space) : OpenPartialHomeomorph X (H n) where
  source := range (P.chartPoint q)
  target := Lelong.domain P.h P.a q
  toFun := P.coordinate q
  invFun z := P.j ((P.a.coord q).symm z)
  map_source' := by
    rintro _ ⟨z,rfl⟩
    rw [P.coordinate_apply]
    exact z.property
  map_target' := fun z hz => ⟨⟨z,hz⟩,rfl⟩
  left_inv' := by
    rintro _ ⟨z,rfl⟩
    rw [P.coordinate_apply]
  right_inv' z hz := P.coordinate_apply q ⟨z,hz⟩
  open_source := (P.chartEmbedding q).isOpen_range
  open_target := (Lelong.domain P.h P.a q).isOpen
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e := (P.chartEmbedding q).isEmbedding.toHomeomorph
    refine (continuous_subtypeVal.comp e.symm.continuous).congr ?_
    rintro ⟨_,z,rfl⟩
    exact (congrArg Subtype.val (e.left_inv z)).trans (P.coordinate_apply q z).symm
  continuousOn_invFun := P.emb.continuous.comp_continuousOn (P.a.coord q).continuousOn_symm

variable [ChartedSpace (H n) X] (hp : P.Compatible)

def inverseFrame (hp : P.Compatible) (z : Lelong.domain P.h P.a q) : H n ≃L[ℝ] H n :=
  (LinearEquiv.ofBijective (P.tangent q z).toLinearMap (hp q z).2).toContinuousLinearEquiv.symm

theorem inverseFrame_I (z : Lelong.domain P.h P.a q) (v : H n) :
    inverseFrame hp z (Complex.I • v) = Complex.I • inverseFrame hp z v := by
  apply (inverseFrame hp z).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have he (u : H n) : P.tangent q z (Complex.I • u) = Complex.I • P.tangent q z u := by
    unfold tangent
    dsimp only
    rw [((hp q z).1.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars',map_smul]
  change _ = P.tangent q z _
  rw [he]
  exact congrArg (Complex.I • ·) ((inverseFrame hp z).symm_apply_apply v).symm

variable (k : Kahler.Background (H n) X)

def inChart (z : Lelong.domain P.h P.a q) : Piece (H n) 2 :=
  (k.coeff (P.chartPoint q z) (P.chartPoint q z)).compContinuousLinearMap
    (inverseFrame hp z).toContinuousLinearMap

theorem inChart_pos (z : Lelong.domain P.h P.a q) : Positive (inChart hp k z) := by
  let S := inverseFrame hp z
  have hv (u v : H n) : inChart hp k z ![u,v] =
      k.coeff (P.chartPoint q z) (P.chartPoint q z) ![S u,S v] := by
    rw [inChart,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hS (v : H n) : S (Complex.I • v) = Complex.I • S v := inverseFrame_I hp z v
  refine ⟨⟨fun u v => ?_,fun u v => ?_⟩,fun u hu => ?_⟩
  · rw [hv]
    exact (k.pos _).real _ _
  · rw [hv,hS,hS,hv]
    exact (k.pos _).invariant _ _
  · rw [Coefficients.thetaEntry,hv,hS]
    exact (k.pos _).pos _ (map_ne_zero_iff _ S.injective |>.mpr hu)

def matrix (z : Lelong.domain P.h P.a q) : OneOne.Mat n := covariant (inChart hp k z)

theorem matrix_pos (z : Lelong.domain P.h P.a q) : (matrix hp k z).PosDef :=
  covariant_pos (inChart_pos hp k z)

theorem matrix_metric (z : Lelong.domain P.h P.a q) :
    (NormalCoordinates.form (fun _ : H n => matrix hp k z) z.val).compContinuousLinearMap
      (P.tangent q z) = k.coeff (P.chartPoint q z) (P.chartPoint q z) := by
  have he : NormalCoordinates.form (fun _ : H n => matrix hp k z) z.val = inChart hp k z :=
    covariant_recover (inChart_pos hp k z).toReal11
  rw [he]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [inChart,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  exact funext fun i => (inverseFrame hp z).apply_symm_apply (v i)

variable (T : Box r ≃L[ℝ] H n)

def realChart (P : Patch n X) (q : P.R.space) (T : Box r ≃L[ℝ] H n) :
    OpenPartialHomeomorph X (Box r) :=
  (P.complexChart q).trans T.symm.toHomeomorph.toOpenPartialHomeomorph

omit [ChartedSpace (H n) X] in
theorem real_target (P : Patch n X) (q : P.R.space) :
    (P.realChart q T).target = T ⁻¹' (Lelong.domain P.h P.a q : Set (H n)) := by
  ext y
  exact and_iff_right (mem_univ _)

omit [ChartedSpace (H n) X] in
theorem real_source (P : Patch n X) (q : P.R.space) :
    (P.realChart q T).source = range (P.chartPoint q) := by
  ext y
  exact and_iff_left (mem_univ _)

theorem real_derivative {y : Box r} (hy : y ∈ (P.realChart q T).target) :
    let x := (P.realChart q T).symm y
    let z : Lelong.domain P.h P.a q := ⟨T y,hy.2⟩
    let f := Kahler.patch (H n) (id : X → X) (P.realChart q T) x
    ContDiffAt ℝ ∞ f y ∧ HasFDerivAt f
      ((inverseFrame hp z).toContinuousLinearMap.comp T.toContinuousLinearMap) y := by
  intro x z f
  let e := (chartAt (H n) x).symm.trans (P.complexChart q)
  have ht : T y ∈ e.target := ⟨hy.2,mem_chart_source (H n) x⟩
  have ha : AnalyticAt ℂ e (e.symm (T y)) := (hp q z).1
  let S := inverseFrame hp z
  have h : HasFDerivAt e S.symm.toContinuousLinearMap (e.symm (T y)) :=
    ha.restrictScalars.differentiableAt.hasFDerivAt
  have hs : ContDiffAt ℝ ∞ e.symm (T y) :=
    e.contDiffAt_symm (f₀' := S.symm) ht h ha.restrictScalars.contDiffAt
  exact ⟨hs.comp y T.contDiff.contDiffAt,
    (e.hasFDerivAt_symm (f' := S.symm) ht h).comp y T.hasFDerivAt⟩

theorem realDomain (hp : P.Compatible) (q : P.R.space) (T : Box r ≃L[ℝ] H n) :
    Kahler.Domain (H n) (fun _ : Unit => P.realChart q T) (id : X → X) where
  smooth _ _ hy := (real_derivative hp T hy).1
  regular _ y hy := by
    rw [id_eq,(real_derivative hp T hy).2.fderiv]
    exact (inverseFrame hp ⟨T y,hy.2⟩).bijective.comp T.bijective

def density (q : P.R.space) (z : Lelong.domain P.h P.a q) : ℂ :=
  2^n * (matrix hp k z).det

theorem density_pos (z : Lelong.domain P.h P.a q) : 0 < density hp k q z :=
  mul_pos (pow_pos (by norm_num : (0 : ℂ) < 2) _) (matrix_pos hp k z).det_pos

theorem read_top (ht : LebesgueFrame T) {y : Box r} (hy : y ∈ (P.realChart q T).target) :
    topIn id (fun _ : Unit => P.realChart q T) (volumeField k id n) () y =
      density hp k q ⟨T y,hy.2⟩ := by
  let z : Lelong.domain P.h P.a q := ⟨T y,hy.2⟩
  let S := inverseFrame hp z
  have hω : pull S.toContinuousLinearMap (put (k.coeff (P.chartPoint q z) (P.chartPoint q z))) =
      put (NormalCoordinates.form (fun _ : H n => matrix hp k z) z.val) := by
    rw [pull_put]
    exact congrArg put (covariant_recover (inChart_pos hp k z).toReal11).symm
  change part (r+1) (pull (fderiv ℝ (Kahler.patch (H n) id (P.realChart q T)
    ((P.realChart q T).symm y)) y)
    (divided (put (k.coeff (P.chartPoint q z) (P.chartPoint q z))) n))
    (ANNS.BoxFormStokes.frame r) = _
  rw [(real_derivative hp T hy).2.fderiv,← pull_comp,divided,map_smul,map_pow,hω,part_pull]
  exact ht.metric (fun _ => matrix hp k z) (z := z.val) (matrix_pos hp k z)

variable [ChartedSpace (Box r) X] {I : Type}
    {c : I → OpenPartialHomeomorph X (Box r)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (N : Kahler.Domain (H n) c (id : X → X))
    [IsManifold 𝓘(ℂ,H n) ∞ X] (hk : k.IsKahler)

include C N hk in
theorem density_cont (ht : LebesgueFrame T) (q : P.R.space) :
    Continuous (density hp k q) := by
  let U := Lelong.domain P.h P.a q
  let u (t : H n) := if h : t ∈ U then divided (put (inChart hp k (q := q) ⟨t,h⟩)) n else 0
  have hu (z : U) : u z = divided (put (inChart hp k z)) n := dite_eq_left z.property
  have he (z : U) : pull (P.tangent q z) (u z) = volumeField k id n (P.chartPoint q z) := by
    have hm : (inChart hp k z).compContinuousLinearMap (P.tangent q z) =
        k.coeff (P.chartPoint q z) (P.chartPoint q z) := by
      rw [← covariant_recover (inChart_pos hp k z).toReal11]
      exact matrix_metric hp k z
    rw [hu,divided,map_smul,map_pow,pull_put,hm]
    rfl
  have hcont := (smooth_chart C N hp (N.d_volume C continuous_id hk n) (u := u) he (r+1)).continuousOn
  let L := ContinuousAlternatingMap.apply ℝ (H n) ℂ (T ∘ ANNS.BoxFormStokes.frame r)
  apply (L.continuous.comp hcont.domRestrict).congr
  intro z
  change part (r+1) (u z.val) (T ∘ ANNS.BoxFormStokes.frame r) = _
  rw [hu,← covariant_recover (inChart_pos hp k z).toReal11]
  exact ht.metric (fun _ => matrix hp k z) (z := 0) (matrix_pos hp k z)

include hp C N hk in
theorem continuous_top (ht : LebesgueFrame T) (q : P.R.space) :
    ContinuousOn (topIn id (fun _ : Unit => P.realChart q T) (volumeField k id n) ())
      (P.realChart q T).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g (y : (P.realChart q T).target) : Lelong.domain P.h P.a q := ⟨T y,y.property.2⟩
  have hg : Continuous g := (T.continuous.comp continuous_subtypeVal).subtype_mk _
  exact ((density_cont hp k T C N hk ht q).comp hg).congr fun y =>
    (read_top hp k T ht y.property).symm

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]

omit [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [IsFiniteMeasure ν] [BorelSpace X] in
include C in
private theorem open_positive {v : I → Box r → ℂ} (hv : VolumeCharts c volume ν v)
    (hc : ∀ i, ContinuousOn (v i) (c i).target)
    (hne : ∀ i y, y ∈ (c i).target → (v i y).re ≠ 0) : ν.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩ hzero
  obtain ⟨i,hi⟩ := C.covers x
  let e := c i
  let y := e x
  have hy : y ∈ e.target := e.map_source hi
  let a := (v i y).re
  let S := e.target ∩ (fun z => (v i z).re * a) ⁻¹' Ioi 0
  have ho : IsOpen S :=
    ((Complex.continuous_re.comp_continuousOn (hc i)).mul continuousOn_const).isOpen_inter_preimage
      e.open_target isOpen_Ioi
  have hw : IsOpen (U ∩ (e.source ∩ e ⁻¹' S)) :=
    hU.inter (e.continuousOn.isOpen_inter_preimage e.open_source ho)
  have hx' : x ∈ U ∩ (e.source ∩ e ⁻¹' S) :=
    ⟨hx,hi,hy,mul_self_pos.mpr (hne i _ hy)⟩
  obtain ⟨w,hc₀,hk,hs,hw₁,hpos⟩ := chart_weight isCompact_singleton hw (singleton_subset_iff.mpr hx')
  have hsub : tsupport w ⊆ e.source := fun _ h => (hs h).2.1
  let f (x : X) : ℂ := w x
  have hf : tsupport f ⊆ tsupport w := closure_mono fun _ h he => h (by simp [f,he])
  have he := hv i f (Complex.continuous_ofReal.comp hc₀)
    (hk.of_isClosed_subset (isClosed_tsupport _) hf) (hf.trans hsub)
  have hf₀ : f =ᵐ[ν] 0 := by
    filter_upwards [show ∀ᵐ t ∂ν, t ∉ U from by simpa [ae_iff] using hzero] with t ht
    exact by_contra fun h => ht (hs (hf (subset_tsupport f h))).1
  let g (z : Box r) := w (e.symm z) • v i z
  have hgi : IntegrableOn g e.target volume :=
    ANNS.OrientedAtlasIntegral.chart_weight_integrable volume e (v i)
      ((hc i).locallyIntegrableOn e.open_target.measurableSet) w hc₀ hk hsub
  have heq : (∫ z in e.target, g z) = 0 := by
    simpa only [f,g,Complex.real_smul] using he.symm.trans (integral_eq_zero_of_ae hf₀)
  let b z := (g z).re * a
  have hb : 0 ≤ᵐ[volume.restrict e.target] b := by
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
    change 0 ≤ (w (e.symm z) • v i z).re * a
    rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,mul_assoc]
    by_cases hn : w (e.symm z) = 0
    · rw [hn,zero_mul]
    have hm : e (e.symm z) ∈ S := (hs (subset_tsupport w hn)).2.2
    rw [e.right_inv hz] at hm
    exact mul_nonneg (hpos _) (le_of_lt hm.2)
  have hc' : ContinuousAt b y := by
    exact (Complex.continuous_re.continuousAt.comp
      ((hc₀.continuousAt.comp (e.continuousAt_symm hy)).smul
        ((hc i).continuousAt (e.open_target.mem_nhds hy)))).mul continuousAt_const
  have hb₀ : b y ≠ 0 := by
    change (w (e.symm (e x)) • v i y).re * a ≠ 0
    rw [e.left_inv hi,hw₁ x rfl,one_smul]
    exact mul_ne_zero (hne i y hy) (hne i y hy)
  have hmass : 0 < volume.restrict e.target (Function.support b) := by
    rw [Measure.restrict_apply' e.open_target.measurableSet]
    have hm : Function.support b ∩ e.target ∈ 𝓝 y :=
      inter_mem (hc'.eventually_ne hb₀) (e.open_target.mem_nhds hy)
    obtain ⟨V,hV,hVo,hyV⟩ := mem_nhds_iff.mp hm
    exact lt_of_lt_of_le (hVo.measure_pos volume ⟨y,hyV⟩) (measure_mono hV)
  have h := (integral_pos_iff_support_of_nonneg_ae hb (hgi.integrable.re.mul_const a)).mpr hmass
  change 0 < ∫ z in e.target, (g z).re * a at h
  have hi : (∫ z in e.target, (g z).re) = (∫ z in e.target, g z).re := integral_re hgi.integrable
  rw [integral_mul_const,hi,heq,Complex.zero_re,zero_mul] at h
  exact lt_irrefl _ h

variable (hd : 2 * n = r+1) (hv : N.HasVolume C k ν)

omit [IsFiniteMeasure ν] [BorelSpace X] in
include hd hk hv in
theorem positive_volume : ν.IsOpenPosMeasure := by
  have hd' : 2 * Module.finrank ℂ (H n) = r+1 := by rw [dimension,hd]
  apply open_positive C (N.charts C hd' hv) (N.continuous_volume C continuous_id hk _)
  intro i y hy h
  let b := LinearEquiv.refl ℂ (H n)
  have hd₀ : 2 * Fintype.card (Fin n) = r+1 := by rw [Fintype.card_fin,hd]
  have hr := (N.frames C).reference_real C (coframes k b id) hd₀ i hy
  have hn := (N.frames C).reference_ne C (coframes k b id) hd₀ i hy
  rw [reference_eq,Fintype.card_fin,N.coefficient_eq C _ i hy] at hr hn
  rw [dimension] at h
  exact hn (Complex.ext h hr)

variable [SigmaCompactSpace X] [IsManifold 𝓘(ℝ,Box r) ∞ X]

include hp hd hk hv in
theorem integral_chart (q : P.R.space) (u : X → ℂ) (hu : Continuous u)
    (hku : HasCompactSupport u) (hs : tsupport u ⊆ range (P.chartPoint q)) :
    (∫ x, u x ∂ν) = ∫ z, u (P.chartPoint q z) * density hp k q z ∂P.haar q := by
  obtain ⟨B,hB⟩ := lebesgue_frame hd
  have : ν.IsOpenPosMeasure := positive_volume k C N hk hd hv
  have hd' : 2 * Module.finrank ℂ (H n) = r+1 := by rw [dimension,hd]
  have hi := N.charts C hd' hv
  have hj := N.volume_pos C hd' continuous_id hk hv
  rw [dimension] at hi hj
  have ht := VolumeCharts.transport C N (realDomain hp q B) hi
    (N.continuous_volume C continuous_id hk _) (fun _ => continuous_top hp k B C N hk hB q) hj
    (fun _ y hy => by
      rw [read_top hp k B hB hy]
      exact (Complex.pos_iff.mp (density_pos hp k _)).1)
  rw [ht () u hu hku (by rwa [real_source])]
  let U := Lelong.domain P.h P.a q
  let f (z : H n) := if h : z ∈ U then u (P.chartPoint q ⟨z,h⟩) * density hp k q ⟨z,h⟩ else 0
  have he (z : U) : f z = u (P.chartPoint q z) * density hp k q z := dite_eq_left z.property
  have eq : (∫ z, u (P.chartPoint q z) * density hp k q z ∂P.haar q) =
      ∫ z in (U : Set (H n)), f z := by
    rw [← integral_subtype_comap U.isOpen.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun z => (he z).symm)
  rw [eq,← hB.1.setIntegral_preimage_emb B.toHomeomorph.toMeasurableEquiv.measurableEmbedding f,
    ← real_target B P q]
  apply setIntegral_congr_fun (P.realChart q B).open_target.measurableSet
  intro y hy
  dsimp only [Function.comp_apply]
  rw [read_top hp k B hB hy]
  exact (he ⟨B y,hy.2⟩).symm

include hd hk hv in
theorem volume_eq (q : P.R.space) :
    ν.restrict (range (P.chartPoint q)) = Measure.map (P.chartPoint q)
      ((P.haar q).withDensity (fun z => ENNReal.ofReal (density hp k q z).re)) := by
  have : ν.IsOpenPosMeasure := positive_volume k C N hk hd hv
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let w := fun z => ENNReal.ofReal (density hp k q z).re
  have hm := (P.chartEmbedding q).continuous.measurable
  let σ := Measure.map (P.chartPoint q) ((P.haar q).withDensity w)
  have he : σ.restrict (range (P.chartPoint q)) = σ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hm.aemeasurable (P.chartEmbedding q).isOpen_range.measurableSet).mpr
    exact Eventually.of_forall fun z => mem_range_self z
  change _ = σ
  rw [← he]
  apply restrict_of_complex_tests (P.chartEmbedding q).isOpen_range
  intro u hu hk' hs
  obtain ⟨B,hB⟩ := lebesgue_frame hd
  have hw : Measurable w :=
    (Complex.continuous_re.comp (density_cont hp k B C N hk hB q)).measurable.ennreal_ofReal
  rw [integral_chart hp k C N hk hd hv q u hu hk' hs]
  unfold σ
  rw [integral_map hm.aemeasurable hu.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  have hz := Complex.pos_iff.mp (density_pos hp k z)
  have hr : ((density hp k q z).re : ℂ) = density hp k q z := Complex.ext rfl hz.2
  rw [show (w z).toReal = _ from ENNReal.toReal_ofReal hz.1.le,Complex.real_smul,hr,mul_comm]

/-- The real atlas volume hypothesis already supplies the whole chart
law needed for the Poincaré–Lelong test. -/
def metricChart (hp : P.Compatible) (k : Kahler.Background (H n) X)
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (N : Kahler.Domain (H n) c (id : X → X))
    (hk : k.IsKahler) (hd : 2 * n = r+1) (hv : N.HasVolume C k ν)
    (q : P.R.space) : MetricChart k ν P q where
  matrix := matrix hp k
  positive := matrix_pos hp k
  metric := matrix_metric hp k
  measurable := (P.chartEmbedding q).continuous.measurable
  volume_eq := volume_eq hp k C N hk hd hv q

end DivisorNeighborhoods.Trace.PL.Patch

namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry MeasureTheory TopologicalSpace Set
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Lelong DivisorCurrent Plurisubharmonic.Representation
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (H n) X] {I : Type} {W : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    {e : Equations Y L} {i : I}

/-- The remaining input to the local divisor integral, for a Borel volume. -/
def Frame.Sources (F : Frame e i) : Prop :=
  ∀ P : Weil.Component F.patch.R,
    (Lelong.div F.patch.h F.f F.regular).val P ≠ 0 → Nonempty (Source F.patch.R P.val)

def Frame.MeasurableCharts (F : Frame e i) : Prop :=
  ∀ q : F.patch.R.space, Measurable (F.patch.chartPoint q)

theorem Frame.measurableCharts [BorelSpace X] (F : Frame e i) : F.MeasurableCharts :=
  fun q => (F.patch.chartEmbedding q).continuous.measurable

/-- Even without specifying the ambient measurable space to be Borel,
measurability of the patch inclusions already forces this on the domain. -/
theorem borel_of_charts [OpensMeasurableSpace X] [SecondCountableTopology X]
    (cover : ∀ x : X, ∃ i, x ∈ W i) (F : ∀ i, Frame e i)
    (hm : ∀ i, (F i).MeasurableCharts) : BorelSpace X := by
  constructor
  apply le_antisymm _ (OpensMeasurableSpace.borel_le (α := X))
  intro s hs
  have hloc (x : X) : ∃ U ∈ 𝓝 x, MeasurableSet[borel X] (s ∩ U) := by
    obtain ⟨j,hj⟩ := cover x
    let P := (F j).patch
    have hx : x ∈ range P.j := (F j).range.symm ▸ hj
    obtain ⟨z,rfl⟩ := hx
    let a := P.a.coord z
    have ha : z ∈ a.source := P.a.mem z
    refine ⟨range (P.chartPoint z),(P.chartEmbedding z).isOpen_range.mem_nhds
      ⟨⟨a z,a.map_source ha⟩,congrArg P.j (a.left_inv ha)⟩,?_⟩
    have hh := hm j z hs
    rw [← image_preimage_eq_inter_range]
    let := borel X
    let : BorelSpace X := ⟨rfl⟩
    exact (P.chartEmbedding z).measurableEmbedding.measurableSet_image' hh
  choose U hU hM using hloc
  obtain ⟨D,hD,hcov⟩ := TopologicalSpace.countable_cover_nhds hU
  have : Countable D := hD.to_subtype
  rw [← inter_univ s,← hcov,biUnion_eq_iUnion,inter_iUnion]
  exact MeasurableSet.iUnion fun x : D => hM x.val

end DivisorNeighborhoods.Trace.PL
