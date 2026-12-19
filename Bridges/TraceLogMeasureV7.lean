module

public import Bridges.TraceCurrentV7
public import Bridges.VolumeTests
public import ANNS.ChapterIII.LogOfSquares
public import ANNS.ChapterIII.PshLocalIntegrability

/-!
# The logarithm preceding (2.8)

Apply ANNS III.2.89 and III.2.82 to the local equations, including
nonreduced equations. ANNS I.8.15 transfers the estimates to the real
volume charts. The volume identity is stated only for continuous tests,
so we use the lower truncations of ANNS I.9 there.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Plurisubharmonic Set Filter MeasureTheory Kahler
open scoped Topology Manifold ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {U : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (e : Equations Y L)

/-- No smoothness or reducedness is required of the support. The
nonzero germ condition excludes identically polar neighbourhoods. -/
theorem log_in_complex_chart {i : I} {x : X} (hx : x ∈ U i)
    (μ : Measure (H n)) [μ.IsAddHaarMeasure] :
    let d := chartAt (H n) x
    let f := e.w i ∘ d.symm
    ∃ V ∈ 𝓝 (d x), IsOpen V ∧ (∀ᵐ y ∂μ.restrict V, f y ≠ 0) ∧
      IntegrableOn (fun y => Real.log (‖f y‖ ^ 2)) V μ := by
  intro d f
  have hc : x ∈ d.source := mem_chart_source _ _
  have ha : AnalyticAt ℂ f (d x) := Coordinates.analytic_pull
    ((e.hol i).contMDiffAt ((L.isOpen i).mem_nhds hx))
  obtain ⟨W,hW,ho,hxW⟩ := mem_nhds_iff.mp ha.eventually_analyticAt
  have hp := Poles.log_psh (f := f) ho (fun _ hz => hW hz)
  have hd : d x ∈ closure {y | (Poles.single ∘ f) y ≠ ⊥} := by
    rw [mem_closure_iff_frequently]
    by_contra hh
    have hzero : ∀ᶠ z in 𝓝 x, e.w i z = 0 := by
      filter_upwards [(d.continuousAt hc).eventually (not_frequently.mp hh),
        d.open_source.mem_nhds hc] with z hz hzs
      by_contra h
      apply hz
      change Poles.single (e.w i (d.symm (d z))) ≠ ⊥
      rw [d.left_inv hzs,Poles.single,ite_eq_right h]
      exact WithBot.coe_ne_bot
    exact e.nonzero i x hx ((e.support i x hx).mpr hzero.self_of_nhds) hzero
  obtain ⟨V,hV,hVo,hne,hi⟩ := hp.local_ball μ ho hxW hd
  refine ⟨V,hV,hVo,?_,?_⟩
  · filter_upwards [hne] with y hy
    intro he
    exact hy (by simp [Poles.single,he])
  · refine hi.congr_fun (fun y _ => ?_) hVo.measurableSet
    by_cases h : f y = 0 <;> simp [realValue,Poles.single,h]

/-- Local pullback through a regular change of real coordinates. The
inverse-Jacobian bound is obtained on a compact neighbourhood. -/
private theorem pull_log {y : Box r} {F : Box r → H n} {T : Box r ≃L[ℝ] H n}
    (hs : ContDiffAt ℝ ∞ F y) (hd : HasFDerivAt F (T : Box r →L[ℝ] H n) y)
    {f : H n → ℂ} {V : Set (H n)} (hV : V ∈ 𝓝 (F y)) (ho : IsOpen V)
    (ha : ∀ᵐ z ∂((volume.map T).restrict V), f z ≠ 0)
    (hi : IntegrableOn (fun z => Real.log (‖f z‖ ^ 2)) V (volume.map T)) :
    ∃ K ∈ 𝓝 y, (∀ᵐ t ∂volume.restrict K, f (F t) ≠ 0) ∧
      IntegrableOn (fun t => Real.log (‖f (F t)‖ ^ 2)) K := by
  let G := T.symm ∘ F
  have hG : ContDiffAt ℝ 1 G y := (T.symm.contDiff.comp_contDiffAt y hs).of_le (by simp)
  have hD : HasFDerivAt G ((T.trans T.symm) : Box r →L[ℝ] Box r) y :=
    T.symm.hasFDerivAt.comp y hd
  let a := hG.toOpenPartialHomeomorph G hD one_ne_zero
  have hy : y ∈ a.source := hG.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have hg : ContDiffAt ℝ 1 a.symm (a y) := hG.to_localInverse hD one_ne_zero
  obtain ⟨W,hw,hw',hw₀⟩ := mem_nhds_iff.mp (hg.eventually (by simp))
  let b := (a.symm.restrOpen W hw').symm
  have hb : y ∈ b.source := ⟨hy,hw₀⟩
  have hb' : ContDiffOn ℝ 1 b.symm b.target :=
    fun _ hz => (show ContDiffAt ℝ 1 a.symm _ from hw hz.2).contDiffWithinAt
  have he (t) : T (b t) = F t := T.apply_symm_apply _
  obtain ⟨K,hK,hyk,hsub⟩ := exists_compact_subset
    (b.continuousOn.isOpen_inter_preimage b.open_source (ho.preimage T.continuous))
    (show y ∈ b.source ∩ b ⁻¹' (T ⁻¹' V) from ⟨hb,by
      simpa only [mem_preimage,he] using mem_of_mem_nhds hV⟩)
  obtain ⟨q,hq,hbound⟩ := ANNS.CoordinateMeasureChange.map_restrict_compact_le
    volume b hb' hK (hsub.trans inter_subset_left)
  have hsub' : b '' K ⊆ T ⁻¹' V := image_subset_iff.mpr (hsub.trans inter_subset_right)
  have hm := (b.continuousOn.mono (hsub.trans inter_subset_left)).aemeasurable
    (μ := volume) hK.measurableSet
  rw [IntegrableOn,Measure.restrict_map T.continuous.measurable ho.measurableSet] at hi
  rw [Measure.restrict_map T.continuous.measurable ho.measurableSet] at ha
  have hi' : IntegrableOn (fun z => Real.log (‖f (T z)‖ ^ 2)) (T ⁻¹' V) :=
    hi.comp_measurable T.continuous.measurable
  have ha' := ae_of_ae_map T.continuous.measurable.aemeasurable ha
  refine ⟨K,mem_interior_iff_mem_nhds.mp hyk,?_,?_⟩
  · have hm' : (volume.restrict K).map b ≪ volume.restrict (b '' K) := by
      intro s hs
      exact nonpos_iff_eq_zero.mp ((hbound s).trans (by simp [hs]))
    have hz := ae_of_ae_map hm (hm'.ae_le
      (ae_restrict_of_ae_restrict_of_subset hsub' ha'))
    simpa only [he] using hz
  · have hh := (((hi'.mono_set hsub').smul_measure hq).mono_measure hbound).comp_aemeasurable hm
    simpa only [Function.comp_def,he,IntegrableOn] using hh

variable [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {J : Type} {c : J → OpenPartialHomeomorph X (Box r)}

open ANNS.OneVariable

private theorem clip_continuous (b : ℝ) : Continuous (clip b Poles.single) := by
  have he : clip b Poles.single = fun z : ℂ => Real.log (max (Real.exp b) (‖z‖ ^ 2)) := by
    funext z
    by_cases h : z = 0
    · simp [h,clip,Poles.single,max_eq_left (Real.exp_pos b).le]
    rw [clip_coe (show Poles.single z = (↑(Real.log (‖z‖ ^ 2)) : WithBot ℝ)
        from ite_eq_right h)]
    have hp := pow_pos (norm_pos_iff.mpr h) 2
    rcases le_total (Real.exp b) (‖z‖ ^ 2) with hl|hl
    · rw [max_eq_right hl,max_eq_right ((Real.le_log_iff_exp_le hp).mpr hl)]
    · rw [max_eq_left hl,max_eq_left ((Real.log_le_iff_le_exp hp).mpr hl),Real.log_exp]
  rw [he]
  exact (continuous_const.max (continuous_id.norm.pow 2)).log
    (fun _ => (lt_of_lt_of_le (Real.exp_pos b) (le_max_left _ _)).ne')

private theorem clip_bound {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    ‖clip (-(m : ℝ)) Poles.single z‖ ≤ ‖Real.log (‖z‖ ^ 2)‖ := by
  rw [clip_coe (show Poles.single z = (↑(Real.log (‖z‖ ^ 2)) : WithBot ℝ)
      from ite_eq_right hz),Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  refine ⟨(neg_abs_le _).trans (le_max_right _ _),max_le ?_ (le_abs_self _)⟩
  exact (neg_nonpos.mpr (Nat.cast_nonneg m)).trans (abs_nonneg _)

/-- Only continuous functions can be substituted in the volume
identity. A single compactly supported weight localizes all floors. -/
private theorem localize_log [LocallyCompactSpace X] {v : J → Box r → ℂ} {j : J}
    (hv : VolumeCharts c volume ν v) (hc : ContinuousOn (v j) (c j).target)
    {x : X} (hx : x ∈ (c j).source) {W : Set X} (ho : IsOpen W) (hw : x ∈ W)
    {f : X → ℂ} (hf : ContinuousOn f W)
    {A : Set (Box r)} (hA : A ∈ 𝓝 (c j x))
    (ha : ∀ᵐ z ∂volume.restrict A, f ((c j).symm z) ≠ 0)
    (hi : IntegrableOn (fun z => Real.log (‖f ((c j).symm z)‖ ^ 2)) A) :
    ∃ S ∈ 𝓝 x, S ⊆ W ∧ (∀ᵐ y ∂ν.restrict S, f y ≠ 0) ∧
      IntegrableOn (fun y => Real.log (‖f y‖ ^ 2)) S ν := by
  let d := c j
  let O := W ∩ (d.source ∩ d ⁻¹' interior A)
  have hO : IsOpen O := ho.inter
    (d.continuousOn.isOpen_inter_preimage d.open_source isOpen_interior)
  obtain ⟨S,hS,hxS,hsub⟩ := exists_compact_subset hO
    (show x ∈ O from ⟨hw,hx,mem_interior_iff_mem_nhds.mpr hA⟩)
  obtain ⟨w,hwc,hwk,hws,hwe,hwn⟩ := chart_weight hS hO hsub
  have hs : tsupport w ⊆ d.source := fun _ h => (hws h).2.1
  let K := d '' tsupport w
  have hK : IsCompact K := hwk.image_of_continuousOn (d.continuousOn.mono hs)
  have ht : K ⊆ d.target := image_subset_iff.mpr (fun _ h => d.map_source (hs h))
  have hr : K ⊆ A := image_subset_iff.mpr (fun _ h => interior_subset (s := A) (hws h).2.2)
  let b := fun y : Box r => w (d.symm y) * ‖v j y‖
  have hb : ContinuousOn b K := ((hwc.comp_continuousOn d.continuousOn_symm).mul
    hc.norm).mono ht
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hb
  let u (m : ℕ) (z : X) := w z * clip (-(m:ℝ)) Poles.single (f z)
  have hu (m : ℕ) : Continuous (u m) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport w
    · exact hwc.continuousAt.mul ((clip_continuous _).continuousAt.comp
        (hf.continuousAt (ho.mem_nhds (hws hz).1)))
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t he
    exact mul_eq_zero_of_left he _
  have hsupp (m : ℕ) : tsupport (u m) ⊆ tsupport w := tsupport_mul_subset_left
  have hik (m : ℕ) : Integrable (u m) ν := (hu m).integrable_of_hasCompactSupport
    (hwk.of_isClosed_subset (isClosed_tsupport _) (hsupp m))
  let l := fun z : Box r => Real.log (‖f (d.symm z)‖ ^ 2)
  let B := ∫ z in K, M * ‖l z‖
  have hbound (m : ℕ) : -B ≤ ∫ t, u m t ∂ν := by
    let g : X → ℂ := fun t => u m t
    have hgs : tsupport g ⊆ tsupport w := Set.Subset.trans
      (closure_mono (show Function.support g ⊆ Function.support (u m) from
        fun _ h he => h (by simp [g,he]))) (hsupp m)
    have hvol := hv j g (Complex.continuous_ofReal.comp (hu m))
      (hwk.of_isClosed_subset (isClosed_tsupport g) hgs) (hgs.trans hs)
    have he : (↑(∫ t, u m t ∂ν) : ℂ) = ∫ z in K, g (d.symm z) * v j z := by
      have eq : (∫ t, g t ∂ν) = (↑(∫ t, u m t ∂ν) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (μ := ν) (f := u m)
      rw [← eq,hvol]
      let a := fun z => g (d.symm z) * v j z
      have hz : ∀ z ∉ K, d.target.indicator a z = 0 := by
        intro z hn
        by_cases hzt : z ∈ d.target
        · rw [indicator_of_mem hzt]
          refine mul_eq_zero_of_left ?_ _
          by_contra h
          exact hn ⟨d.symm z,hgs (subset_tsupport g h),d.right_inv hzt⟩
        exact indicator_of_notMem hzt _
      change (∫ z in d.target, a z) = _
      rw [← integral_indicator d.open_target.measurableSet,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      exact setIntegral_congr_fun hK.measurableSet (fun z h => indicator_of_mem (ht h) _)
    have hnorm : ‖∫ t, u m t ∂ν‖ ≤ B := by
      rw [← Complex.norm_real,he]
      apply norm_integral_le_of_norm_le ((hi.mono_set hr).norm.const_mul M)
      filter_upwards [ae_restrict_mem hK.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hr ha] with z hz hne
      dsimp only [g,u]
      rw [norm_mul,Complex.norm_real,norm_mul,mul_right_comm]
      refine mul_le_mul ?_ (clip_bound hne m) (norm_nonneg _) ?_
      · simpa only [b,norm_mul,norm_norm] using hM z hz
      · exact (norm_nonneg _).trans (hM z hz)
    rw [Real.norm_eq_abs] at hnorm
    exact (abs_le.mp hnorm).1
  let Z := {y | 0 < w y}
  have hz : MeasurableSet Z := (isOpen_lt continuous_const hwc).measurableSet
  have hsz : S ⊆ Z := fun y hy => show 0 < w y by rw [hwe y hy]; exact zero_lt_one
  obtain ⟨hne,hint,_⟩ := remove_floor (μ := ν.restrict Z) (u := Poles.single)
    (T := f) (p := w) (ae_restrict_mem hz) (fun m => (hik m).integrableOn) (-B)
    (fun m => by
      change -B ≤ ∫ t in Z, u m t ∂ν
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (show ∀ t ∉ Z, u m t = 0 from fun t ht =>
          mul_eq_zero_of_left (le_antisymm (not_lt.mp ht) (hwn t)) _)]
      exact hbound m)
  refine ⟨S,mem_interior_iff_mem_nhds.mp hxS,hsub.trans inter_subset_left,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsz hne] with y hy
    intro h
    exact hy (by simp [Poles.single,h])
  · refine (IntegrableOn.mono_set hint hsz).congr_fun (fun y hy => ?_) hS.measurableSet
    by_cases he : f y = 0 <;> simp [hwe y hy,ANNS.OneVariable.realPart,Poles.single,he]

variable [IsManifold 𝓘(ℂ,H n) ∞ X] [ChartedSpace (Box r) X]
    (N : Kahler.Domain (H n) c (id : X → X))
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    {k : Kahler.Background (H n) X} (hk : k.IsKahler) (hv : N.HasVolume C k ν)

include hk hv in
/-- Transfer the local ANNS conclusion through the Kähler volume
charts, using the ordinary real derivative of the coordinate map. -/
theorem log_measure_near {i : I} {x : X} (hx : x ∈ U i) :
    ∃ S ∈ 𝓝 x, (∀ᵐ y ∂ν.restrict S, y ∉ Y) ∧
      IntegrableOn (fun y => Real.log (‖e.w i y‖ ^ 2)) S ν := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨j,hj⟩ := C.covers x
  let d := c j
  let y := d x
  let a := chartAt (H n) x
  have hy : y ∈ d.target := d.map_source hj
  have hex : d.symm y = x := d.left_inv hj
  let T := N.iso j hy
  let F := a ∘ d.symm
  have hF : ContDiffAt ℝ ∞ F y := by
    have h := N.smooth j y hy
    change ContDiffAt ℝ ∞ (chartAt (H n) (d.symm y) ∘ d.symm) y at h
    rw [hex] at h
    exact h
  have hD : HasFDerivAt F (T : Box r →L[ℝ] H n) y := by
    have h : HasFDerivAt (chartAt (H n) (d.symm y) ∘ d.symm) (T : Box r →L[ℝ] H n) y :=
      ((N.smooth j y hy).differentiableAt (by simp)).hasFDerivAt
    rw [hex] at h
    exact h
  obtain ⟨V,hV,ho,ha,hi⟩ := log_in_complex_chart e hx (volume.map T)
  have hV' : V ∈ 𝓝 (F y) := by simpa only [F,Function.comp_apply,hex] using hV
  obtain ⟨K,hK,hne,hint⟩ := pull_log hF hD hV' ho ha hi
  have hsrc : d.symm ⁻¹' a.source ∈ 𝓝 y :=
    (d.continuousAt_symm hy).preimage_mem_nhds (a.open_source.mem_nhds
      (show d.symm y ∈ a.source by rw [hex]; exact mem_chart_source _ _))
  let A := interior (K ∩ d.symm ⁻¹' a.source)
  have hA : A ∈ 𝓝 y := interior_mem_nhds.mpr (inter_mem hK hsrc)
  have hs : A ⊆ K := interior_subset.trans inter_subset_left
  have he (z : Box r) (hz : z ∈ A) : (chartAt (H n) x).symm (F z) = d.symm z :=
    a.left_inv (interior_subset hz).2
  have hna : ∀ᵐ z ∂volume.restrict A, e.w i (d.symm z) ≠ 0 := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hs hne] with z hz h
    simpa only [Function.comp_apply,he z hz] using h
  have hia : IntegrableOn (fun z => Real.log (‖e.w i (d.symm z)‖ ^ 2)) A := by
    refine (hint.mono_set hs).congr_fun (fun z hz => ?_) isOpen_interior.measurableSet
    simp only [Function.comp_apply,he z hz]
  have hc := (N.frames C).chart_continuous
    (N.d_volume C continuous_id hk ((r+1)/2)) j
  obtain ⟨S,hS,hsub,h₁,h₂⟩ := localize_log hv hc hj (L.isOpen i) hx
    (e.hol i).continuousOn hA hna hia
  refine ⟨S,hS,?_,h₂⟩
  filter_upwards [h₁,ae_restrict_of_ae_restrict_of_subset hsub
    (ae_restrict_mem (L.isOpen i).measurableSet)] with z hz hzi
  exact mt (e.support i z hzi).mp hz

/-- Both measure-theoretic inputs of the local Poincaré–Lelong
step follow from the Kähler volume convention and the divisor equations. -/
theorem log_measure [SigmaCompactSpace X] (cover : ∀ x : X, ∃ i, x ∈ U i)
    (e : Equations Y L) (N : Kahler.Domain (H n) c (id : X → X))
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (hk : k.IsKahler) (hv : N.HasVolume C k ν) :
    (∀ᵐ x ∂ν, x ∉ Y) ∧ (∀ i, ∀ S : Set X, IsCompact S → S ⊆ U i →
      IntegrableOn (fun x => Real.log (‖e.w i x‖ ^ 2)) S ν) := by
  constructor
  · have h (x : X) : ∃ S ∈ 𝓝 x, ∀ᵐ y ∂ν.restrict S, y ∉ Y := by
      obtain ⟨i,hi⟩ := cover x
      obtain ⟨S,hS,ha,_⟩ := log_measure_near e N C hk hv hi
      exact ⟨S,hS,ha⟩
    choose V hV ha using h
    obtain ⟨t,ht,_,hs⟩ := isLindelof_univ.elim_nhds_subcover V (fun x _ => hV x)
    have he := (ae_restrict_biUnion_iff V ht (fun y => y ∉ Y)).mpr (fun i _ => ha i)
    simpa only [Measure.restrict_univ] using ae_restrict_of_ae_restrict_of_subset hs he
  · intro i S hS hs
    have h : LocallyIntegrableOn (fun x => Real.log (‖e.w i x‖ ^ 2)) (U i) ν := by
      intro x hx
      obtain ⟨V,hV,_,hi⟩ := log_measure_near e N C hk hv hx
      exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hi⟩
    exact h.integrableOn_compact_subset hs hS

end DivisorNeighborhoods.Trace
