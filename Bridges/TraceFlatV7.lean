module

public import Bridges.TraceMetricV7
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # The unit length frames in the equality case of Theorem 1.1 -/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Filter Set Kahler Complex Exterior Coefficients
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- In a ball with zero ddᶜ, integrate the conjugate differential.
The resulting holomorphic function has real part exactly the weight. -/
theorem holomorphic_weight {D : Set E} (hc : Convex ℝ D) (ho : IsOpen D) (f : E → ℝ)
    (hs : ∀ z ∈ D, ContDiffAt ℝ 2 f z) (hz : ∀ z ∈ D, Connection.ddc f z = 0) :
    ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ ∀ z ∈ D, (F z).re = f z := by
  let T := (ContinuousLinearMap.compL ℝ E E ℝ).flip (Connection.J E)
  let alpha : E → E →L[ℝ] ℝ := T ∘ fderiv ℝ f
  have hd (z : E) (h : z ∈ D) :=
    ((hs z h).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdalpha : DifferentiableOn ℝ alpha D :=
    fun z h => (T.differentiableAt.comp z (hd z h)).differentiableWithinAt
  have hsym (z : E) (h : z ∈ D) (v w : E) :
      fderiv ℝ alpha z v w = fderiv ℝ alpha z w v := by
    rw [show alpha = T ∘ fderiv ℝ f from rfl,
      fderiv_comp z T.differentiableAt (hd z h), T.fderiv]
    have he := ddc_eval (hs z h) w v
    rw [hz z h,show (0 : Exterior.Piece E 2) ![w,v] = 0 from rfl,eq_comm,Complex.ofReal_eq_zero,
      div_eq_zero_iff] at he
    exact sub_eq_zero.mp (he.resolve_right (by positivity))
  obtain ⟨g,hg⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hdalpha hsym
  let F := fun z => (f z : ℂ) - I * (g z : ℂ)
  refine ⟨F,Oka.Cauchy.analyticOnNhd_of_differentiableOn ho ?_, fun z _ => by simp [F]⟩
  intro z h
  have hreal := (ofRealCLM.hasFDerivAt.comp z
    ((hs z h).differentiableAt (by simp)).hasFDerivAt).sub
      ((ofRealCLM.hasFDerivAt.comp z (hg z h)).const_mul I)
  suffices DifferentiableAt ℂ F z from this.differentiableWithinAt
  refine (differentiableAt_iff_restrictScalars ℝ hreal.differentiableAt).mpr
    ⟨StrongDual.extendRCLike (fderiv ℝ f z),?_⟩
  rw [hreal.fderiv]
  ext v
  rfl

variable {M J : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) (g : Reference L)

omit [FiniteDimensional ℝ E] in
private theorem ddc_zero_in_chart {u : M → ℝ} {y x : M}
    (hy : y ∈ (chartAt E x).source) (hs : SmoothAt E u y) (hz : levi E u y = 0) :
    Connection.ddc (localFn E u x) (chartAt E x y) = 0 := by
  rw [hs.levi_change hy] at hz
  apply ext₂
  intro v w
  obtain ⟨a,ha⟩ := change_surjective hy v
  obtain ⟨b,hb⟩ := change_surjective hy w
  have he := congrArg (fun t : Exterior.Piece E 2 => t ![a,b]) hz
  rw [← ha,← hb]
  have he' : change E y x ∘ ![a,b] = ![change E y x a,change E y x b] := by
    funext j; fin_cases j <;> rfl
  simpa [he'] using he

omit [FiniteDimensional ℝ E] in
include cover in
/-- Multiply the given frame by the exponential of half a holomorphic
function whose real part is the metric weight. -/
theorem local_unit_frame (hzero : ∀ x, g.curvature cover x = 0) {x : M} {i : J} (hx : x ∈ W i) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ W i ∧ ∃ a : M → ℂ,
      ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ a U ∧ ∀ y ∈ U, g.r i y * ‖a y‖ ^ 2 = 1 := by
  let e := chartAt E x
  let f := g.frameWeight i
  let u := localFn E f x
  have hxe : x ∈ e.source := mem_chart_source E x
  have hv := e.map_source hxe
  have hl : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hxe] using (e.continuousAt_symm hv).tendsto
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds hv)
    (hl ((L.isOpen i).mem_nhds hx)))
  let B := Metric.ball (e x) r
  have hs (z : E) (hz : z ∈ B) :
      ContDiffAt ℝ 2 u z ∧ Connection.ddc u z = 0 := by
    obtain ⟨ht,hi⟩ := hr' hz
    have h₁ : SmoothAt E f (e.symm z) := g.frameWeight_smooth hi
    have h₂ : levi E f (e.symm z) = 0 := (g.curvature_frame cover hi).symm.trans (hzero _)
    have h₃ := h₁.overlap (e.map_target ht)
    have h₄ := ddc_zero_in_chart (e.map_target ht) h₁ h₂
    rw [show chartAt E x (e.symm z) = z from e.right_inv ht] at h₃ h₄
    exact ⟨h₃.of_le (by simp),h₄⟩
  obtain ⟨F,hF,he⟩ := holomorphic_weight (convex_ball (e x) r) Metric.isOpen_ball u
    (fun z hz => (hs z hz).1) (fun z hz => (hs z hz).2)
  let U := e.source ∩ e ⁻¹' B
  have hiU (y : M) (hy : y ∈ U) : y ∈ W i := by
    have h : e.symm (e y) ∈ W i := (hr' hy.2).2
    rwa [e.left_inv hy.1] at h
  refine ⟨U,e.isOpen_inter_preimage Metric.isOpen_ball,⟨hxe,Metric.mem_ball_self hr⟩,
    fun _ hy => hiU _ hy,fun y => Complex.exp (F (e y) / 2),?_,?_⟩
  · intro y hy
    have hA : AnalyticAt ℂ (fun z => Complex.exp (F z / 2)) (e y) :=
      ((hF _ hy.2).div_const).cexp
    exact (hA.contDiffAt.contMDiffAt.comp y
      (contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy.1))).contMDiffWithinAt
  · intro y hy
    have hv' : (F (e y)).re = -Real.log (g.r i y) := by
      rw [he _ hy.2]
      change -Real.log (g.r i (e.symm (e y))) = _
      rw [e.left_inv hy.1]
    rw [Complex.norm_exp,Complex.div_ofNat_re,hv',sq,← Real.exp_add,add_halves,
      Real.exp_neg,Real.exp_log (g.pos i y (hiU y hy)),mul_inv_cancel₀ (g.pos i y (hiU y hy)).ne']

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] in
private theorem unit_constant {U : Set M} (ho : IsOpen U) {a : M → ℂ}
    (ha : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ a U) (hu : ∀ y ∈ U, ‖a y‖ = 1) :
    IsLocallyConstant (fun y : U => a y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let e := chartAt E (x : M)
  let b := a ∘ e.symm
  have hx : (x : M) ∈ e.source := mem_chart_source E _
  have hl : Tendsto e.symm (𝓝 (e x)) (𝓝 (x : M)) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  have hd : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ b z := by
    filter_upwards [hl.eventually (ho.eventually_mem x.property),
      e.open_target.eventually_mem (e.map_source hx)] with z hz ht
    exact ((ha.contMDiffAt (ho.mem_nhds hz)).comp z
      (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds ht))).contDiffAt.differentiableAt
        (by simp)
  have hm : IsLocalMax (norm ∘ b) (e x) := by
    filter_upwards [hl.eventually (ho.eventually_mem x.property)] with z hz
    change ‖a (e.symm z)‖ ≤ ‖a (e.symm (e x))‖
    rw [hu _ hz,e.left_inv hx,hu _ x.property]
  have he := Complex.eventually_eq_of_isLocalMax_norm hd hm
  have ht := (continuous_subtypeVal.tendsto x)
  filter_upwards [ht.eventually ((e.continuousAt hx).eventually he),
    ht.eventually (e.open_source.eventually_mem hx)] with y hy hy'
  simpa only [b,Function.comp_apply,e.left_inv hy',e.left_inv hx] using hy

/-- Local holomorphic frames indexed by their centers, with unitary
constant changes of frame on connected components of the overlaps.
The factor a multiplies the original frame indexed by i. -/
structure UnitaryFrames (L : Flat.LineCocycle (E := E) W) where
  U : M → Set M
  isOpen : ∀ x, IsOpen (U x)
  mem : ∀ x, x ∈ U x
  i : M → J
  sub : ∀ x, U x ⊆ W (i x)
  a : M → M → ℂ
  hol : ∀ x, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (a x) (U x)
  ne : ∀ x y, y ∈ U x → a x y ≠ 0
  t : Ueda.Flat.Cocycle U
  compatible : ∀ x y z, z ∈ U x ∩ U y →
    a x z * t.toComplex U x y z = L.g (i x) (i y) z * a y z

omit [FiniteDimensional ℝ E] in
/-- The unit length frames have holomorphic transition functions of norm
one. Local constancy follows from the maximum modulus principle. -/
theorem unitary_frames (hzero : ∀ x, g.curvature cover x = 0) :
    ∃ F : UnitaryFrames L, ∀ x y, y ∈ F.U x → g.r (F.i x) y * ‖F.a x y‖ ^ 2 = 1 := by
  let i := fun x => (cover x).choose
  have hi (x : M) : x ∈ W (i x) := (cover x).choose_spec
  choose U ho hm hs h using fun x => local_unit_frame cover g hzero (hi x)
  choose a ha hu using h
  have hn (x z : M) (h : z ∈ U x) : a x z ≠ 0 := by
    intro he
    simpa [he] using hu x z h
  let t := fun x y z => L.g (i x) (i y) z * a y z / a x z
  have ht (x y : M) : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (t x y) (U x ∩ U y) := by
    simp only [t,div_eq_mul_inv]
    exact (((L.hol _ _).mono (inter_subset_inter (hs x) (hs y))).mul
      ((ha y).mono inter_subset_right)).mul
      (((ha x).mono inter_subset_left).inv₀ (fun z hz => hn x z hz.1))
  have htU (x y z : M) (hx : z ∈ U x) (hy : z ∈ U y) : ‖t x y z‖ = 1 := by
    have h₁ := hu x z hx
    have h₂ := hu y z hy
    rw [g.change (i x) (i y) z ⟨hs x hx,hs y hy⟩,mul_assoc,← mul_pow,← norm_mul] at h₂
    have he := mul_left_cancel₀ (g.pos (i x) z (hs x hx)).ne' (h₂.trans h₁.symm)
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
    dsimp only [t]
    rw [norm_div,hnorm,div_self (norm_ne_zero_iff.mpr (hn x z hx))]
  have hl (x y z p : M) (hx : p ∈ U x) (hy : p ∈ U y) (hz : p ∈ U z) :
      t x y p * t y z p = t x z p := by
    have hx' := hn x p hx
    have hy' := hn y p hy
    have law := L.law (i x) (i y) (i z) p ⟨⟨hs x hx,hs y hy⟩,hs z hz⟩
    dsimp only [t]
    rw [← law]
    field_simp
  let b := Ueda.Flat.Cocycle.ofComplex U t htU
    (fun x y => unit_constant ((ho x).inter (ho y)) (ht x y)
      (fun z h => htU x y z h.1 h.2)) hl
  refine ⟨⟨U,ho,hm,i,hs,a,ha,hn,b,?_⟩,hu⟩
  intro x y z hz
  have he : b.toComplex U x y z = t x y z := by
    simp [b,Ueda.Flat.Cocycle.ofComplex,Ueda.Flat.Cocycle.toComplex,hz.1,hz.2]
  rw [he]
  exact mul_div_cancel₀ _ (hn x z hz.1)

namespace UnitaryFrames

variable (F : UnitaryFrames L)

/-- Coefficient of the unitary frame at x in the original frame j. -/
def factor (j : J) (x z : M) := L.g j (F.i x) z * F.a x z

section
omit [IsManifold 𝓘(ℂ,E) ∞ M] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]

theorem factor_ne {j : J} {x z : M} (hj : z ∈ W j) (hx : z ∈ F.U x) :
    F.factor j x z ≠ 0 :=
  mul_ne_zero (L.ne _ _ z ⟨hj,F.sub _ hx⟩) (F.ne _ _ hx)

theorem factor_hol {j : J} {x z : M} (hj : z ∈ W j) (hx : z ∈ F.U x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (F.factor j x) z :=
  ((L.hol j (F.i x)).contMDiffAt (((L.isOpen j).inter (L.isOpen _)).mem_nhds
    ⟨hj,F.sub x hx⟩)).mul ((F.hol x).contMDiffAt ((F.isOpen x).mem_nhds hx))

theorem factor_norm {j : J} {x z : M} (hj : z ∈ W j) (hx : z ∈ F.U x) :
    ‖F.factor j z z‖ = ‖F.factor j x z‖ := by
  have he : F.factor j x z * F.t.toComplex F.U x z z = F.factor j z z := by
    rw [factor,factor,mul_assoc,F.compatible x z z ⟨hx,F.mem z⟩,← mul_assoc,
      L.law j _ _ z ⟨⟨hj,F.sub _ hx⟩,F.sub _ (F.mem z)⟩]
  rw [← he,norm_mul,F.t.toComplex_unit,mul_one]

end

/-- The metric that makes the unitary frames orthonormal, expressed in
the original atlas. The center in the formula can be held fixed locally. -/
def metric : Reference L where
  r j z := (‖F.factor j z z‖ ^ 2)⁻¹
  pos j z hz := inv_pos.mpr (pow_pos (norm_pos_iff.mpr (F.factor_ne hz (F.mem z))) _)
  smooth j := by
    intro x hx
    have hf := Patching.real_smooth (F.factor_hol hx (F.mem x))
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (F.factor j x x) :=
      contDiffAt_id.norm_sq ℂ
    have hd := (hn.contMDiffAt.comp x hf).inv₀
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (F.factor_ne hx (F.mem x))))
    apply ContMDiffAt.contMDiffWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [(L.isOpen j).eventually_mem hx,
      (F.isOpen x).eventually_mem (F.mem x)] with z hj hz
    simp only [Function.comp_apply,F.factor_norm hj hz]
  change i j z hz := by
    have he : L.g i j z * F.factor j z z = F.factor i z z := by
      rw [factor,factor,← mul_assoc,L.law i j _ z ⟨hz,F.sub _ (F.mem z)⟩]
    have hn := norm_ne_zero_iff.mpr (L.ne i j z hz)
    rw [← he,norm_mul,mul_pow,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem curvature_zero (x : M) : F.metric.curvature cover x = 0 := by
  obtain ⟨i,hi⟩ := cover x
  have ha := (F.metric.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi)
  have hb : ∀ᶠ y in 𝓝 x, 1 = F.metric.r i y * ‖F.factor i x y‖ ^ 2 := by
    filter_upwards [(L.isOpen i).eventually_mem hi,
      (F.isOpen x).eventually_mem (F.mem x)] with y hy hy'
    change 1 = (‖F.factor i y y‖ ^ 2)⁻¹ * _
    rw [F.factor_norm hy hy',inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (F.factor_ne hy hy')))]
  have he := levi_log_mul (b := fun _ => 1) ha (F.metric.pos i x hi)
    (F.factor_hol hi (F.mem x)) (F.factor_ne hi (F.mem x)) hb
  rw [F.metric.curvature_frame cover hi]
  unfold Reference.frameWeight
  rw [← he]
  apply ext₂
  intro v w
  change Connection.ddc (fun _ : E => -Real.log 1) (chartAt E x x) ![v,w] = 0
  rw [ddc_eval contDiffAt_const]
  simp

end UnitaryFrames

omit [FiniteDimensional ℝ E] in
theorem unitary_iff_flat_metric :
    Nonempty (UnitaryFrames L) ↔ ∃ k : Reference L, ∀ x, k.curvature cover x = 0 := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.metric,F.curvature_zero cover⟩
  · rintro ⟨k,hk⟩
    exact ⟨(unitary_frames cover k hk).choose⟩

end DivisorNeighborhoods.Trace
