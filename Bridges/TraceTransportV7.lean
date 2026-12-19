module

public import Bridges.TraceDifferentialV7
public import Bridges.TracePatchV7
public import Bridges.TraceRealizeV7

/-!
# Passing the compact tests in (2.8) to the real atlas

The point-frame map is the derivative of the actual patch coordinate.
Compare the two derivatives in a real integration chart, using uniqueness
of the germ derivative and faithfulness of the ANNS exterior realization.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set MeasureTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Lelong DivisorCurrent Plurisubharmonic.Representation
open scoped Topology Manifold ContDiff NNReal ENNReal Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

open Exterior ChartTest
variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {P : Patch n X} {q : P.R.space}

namespace Patch

def tangent (P : Patch n X) (q : P.R.space) (z : Lelong.domain P.h P.a q) :
    H n →L[ℝ] H n :=
  let x := P.chartPoint q z
  fderiv ℝ (P.coordinate q ∘ (chartAt (H n) x).symm) (chartAt (H n) x x)

theorem tangent_turn (hp : P.Compatible) (z : Lelong.domain P.h P.a q)
    (a : Total (H n)) :
    pull (P.tangent q z) (pull (Connection.J (H n)) a) =
      pull (Connection.J (H n)) (pull (P.tangent q z) a) := by
  rw [pull_comp,pull_comp]
  have he : (Connection.J (H n)).comp (P.tangent q z) =
      (P.tangent q z).comp (Connection.J (H n)) := by
    unfold tangent
    dsimp only
    rw [((hp q z).1.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,Connection.J,smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.coe_restrictScalars',map_smul]
  rw [he]

variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (N : Kahler.Domain (H n) c (id : X → X))

theorem transition (hp : P.Compatible) (i : J) {y : ANNS.BoxFormStokes.Model r}
    (hy : y ∈ (c i).target) (z : Lelong.domain P.h P.a q)
    (hz : P.chartPoint q z = (c i).symm y) :
    ContDiffAt ℝ ∞ (P.coordinate q ∘ (c i).symm) y ∧
    fderiv ℝ (P.coordinate q ∘ (c i).symm) y =
      (P.tangent q z).comp ((N.frames C).tangent (c i) y) := by
  let x := (c i).symm y
  let g := Kahler.patch (H n) (id : X → X) (c i) x
  let k := P.coordinate q ∘ (chartAt (H n) x).symm
  have hg : ContDiffAt ℝ ∞ g y := N.smooth i y hy
  have hk : AnalyticAt ℂ k (g y) := by
    have h := (hp q z).1
    rw [hz] at h
    exact h
  have he : P.coordinate q ∘ (c i).symm =ᶠ[𝓝 y] k ∘ g := by
    filter_upwards [((c i).continuousAt_symm hy).eventually
      ((chartAt (H n) x).open_source.eventually_mem (mem_chart_source (H n) x))] with t ht
    change P.coordinate q ((c i).symm t) =
      P.coordinate q ((chartAt (H n) x).symm (chartAt (H n) x ((c i).symm t)))
    rw [(chartAt (H n) x).left_inv ht]
  refine ⟨((hk.restrictScalars.contDiffAt).comp y hg).congr_of_eventuallyEq he,?_⟩
  rw [he.fderiv_eq,fderiv_comp y hk.restrictScalars.differentiableAt
    (hg.differentiableAt (by simp)),N.tangent C i hy]
  unfold tangent
  rw [hz]
  rfl

/-- Compare derivatives at one point using an integration chart through it. -/
theorem compare_derivative (hp : P.Compatible) {a b : X → Total (H n)}
    {u v w : H n → Total (H n)} (hd : (N.frames C).Derivative c a b)
    (ha : ∀ z : Lelong.domain P.h P.a q, pull (P.tangent q z) (u z) = a (P.chartPoint q z))
    (hb : ∀ z : Lelong.domain P.h P.a q, pull (P.tangent q z) (w z) = b (P.chartPoint q z))
    (hu : ∀ x ∈ Lelong.domain P.h P.a q, GermD x u (v x))
    (z : Lelong.domain P.h P.a q) : w z = v z := by
  obtain ⟨i,hi⟩ := C.covers (P.chartPoint q z)
  let y := c i (P.chartPoint q z)
  have hy : y ∈ (c i).target := (c i).map_source hi
  have hz : P.chartPoint q z = (c i).symm y := ((c i).left_inv hi).symm
  let f := P.coordinate q ∘ (c i).symm
  have hfy : f y = z.val := by
    change P.coordinate q ((c i).symm y) = _
    rw [← hz,P.coordinate_apply]
  obtain ⟨hf,hdf⟩ := transition C N hp i hy z hz
  have hg := pull_germ hf (hu (f y) (hfy.symm ▸ z.property))
  have hmem := (P.chartEmbedding q).isOpen_range.mem_nhds
    (show (c i).symm y ∈ range (P.chartPoint q) from ⟨z,hz⟩)
  have he : (fun t => pull (fderiv ℝ f t) (u (f t))) =ᶠ[𝓝 y] (N.frames C).coord (c i) a := by
    filter_upwards [(c i).open_target.mem_nhds hy,((c i).continuousAt_symm hy).eventually hmem]
      with t ht ht'
    obtain ⟨s,hs⟩ := ht'
    change pull (fderiv ℝ (P.coordinate q ∘ (c i).symm) t) (u (P.coordinate q ((c i).symm t))) =
      pull ((N.frames C).tangent (c i) t) (a ((c i).symm t))
    rw [(transition C N hp i ht s hs).2,← pull_comp,← hs,P.coordinate_apply,ha]
  have h := (hd i y hy).unique (hg.localize he)
  change pull ((N.frames C).tangent (c i) y) (b ((c i).symm y)) =
    pull (fderiv ℝ (P.coordinate q ∘ (c i).symm) y) (v (f y)) at h
  rw [hfy,hdf,← pull_comp,← hz,← hb] at h
  let S := (LinearEquiv.ofBijective (P.tangent q z).toLinearMap (hp q z).2).toContinuousLinearEquiv
  apply pull_injective (P.tangent q z) S.symm.toContinuousLinearMap
    (ContinuousLinearMap.ext fun t => S.apply_symm_apply t)
  rw [N.tangent C i hy] at h
  exact pull_injective _ (N.iso i hy).symm.toContinuousLinearMap
    (ContinuousLinearMap.ext fun t => (N.iso i hy).apply_symm_apply t) h

end Patch

namespace Patch

/-- Smoothness of a form can be checked after a smooth change of coordinates. -/
private theorem smooth_of_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {y : E} {f : E → H n}
    {a : E → Total E} {b : H n → Total (H n)} (p : ℕ)
    (ha : ContDiffAt ℝ ∞ (fun t => part p (a t)) y)
    (h : ∀ᶠ t in 𝓝 y, ContDiffAt ℝ ∞ f t ∧ Function.Bijective (fderiv ℝ f t) ∧
      pull (fderiv ℝ f t) (b (f t)) = a t) :
    ContDiffAt ℝ ∞ (fun x => part p (b x)) (f y) := by
  obtain ⟨hf,hb,_⟩ := h.self_of_nhds
  let L := (LinearEquiv.ofBijective (fderiv ℝ f y).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt f L.toContinuousLinearMap y :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  have ht : f y ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hy : e.symm (f y) = y := hf.localInverse_apply_image hd (by simp)
  have hg : ContDiffAt ℝ ∞ e.symm (f y) := hf.to_localInverse hd (by simp)
  have ha' : ContDiffAt ℝ ∞ (fun t => part p (a t)) (e.symm (f y)) := hy.symm ▸ ha
  have hev : ∀ᶠ t in 𝓝 (e.symm (f y)), ContDiffAt ℝ ∞ f t ∧
      Function.Bijective (fderiv ℝ f t) ∧ pull (fderiv ℝ f t) (b (f t)) = a t := by
    rw [hy]; exact h
  apply (ANNS.FormPullback.pullback_contDiffAt e.symm _ hg ha').congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht,hg.continuousAt.eventually hev] with x hx hv
  obtain ⟨hs,hj,he⟩ := hv
  let R := (LinearEquiv.ofBijective (fderiv ℝ f (e.symm x)).toLinearMap hj).toContinuousLinearEquiv
  have hr : HasFDerivAt e.symm R.symm.toContinuousLinearMap x :=
    e.hasFDerivAt_symm hx (f' := R) (hs.differentiableAt (by simp)).hasFDerivAt
  have hi : (fderiv ℝ f (e.symm x)).comp (fderiv ℝ e.symm x) = ContinuousLinearMap.id ℝ (H n) := by
    rw [hr.fderiv]
    exact ContinuousLinearMap.ext fun t => R.apply_symm_apply t
  change part p (b x) = (part p (a (e.symm x))).compContinuousLinearMap (fderiv ℝ e.symm x)
  rw [← part_pull,← he,pull_comp,hi,pull_id,show f (e.symm x) = x from e.right_inv hx]

variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (N : Kahler.Domain (H n) c (id : X → X))

theorem smooth_chart (hp : P.Compatible) {a b : X → Total (H n)}
    (hd : (N.frames C).Derivative c a b) {u : H n → Total (H n)}
    (ha : ∀ z : Lelong.domain P.h P.a q, pull (P.tangent q z) (u z) = a (P.chartPoint q z))
    (p : ℕ) : ContDiffOn ℝ ∞ (fun t => part p (u t)) (Lelong.domain P.h P.a q) := by
  intro x hx
  let z : Lelong.domain P.h P.a q := ⟨x,hx⟩
  obtain ⟨i,hi⟩ := C.covers (P.chartPoint q z)
  let y := c i (P.chartPoint q z)
  have hy : y ∈ (c i).target := (c i).map_source hi
  have hz : P.chartPoint q z = (c i).symm y := ((c i).left_inv hi).symm
  let f := P.coordinate q ∘ (c i).symm
  have hfy : f y = x := by
    change P.coordinate q ((c i).symm y) = _
    rw [← hz,P.coordinate_apply]
  have hmem := (P.chartEmbedding q).isOpen_range.mem_nhds
    (show (c i).symm y ∈ range (P.chartPoint q) from ⟨z,hz⟩)
  apply ContDiffAt.contDiffWithinAt
  rw [← hfy]
  apply smooth_of_pull (a := (N.frames C).coord (c i) a) p ((hd i y hy).smooth p)
  filter_upwards [(c i).open_target.mem_nhds hy,((c i).continuousAt_symm hy).eventually hmem]
    with t ht ht'
  obtain ⟨s,hs⟩ := ht'
  obtain ⟨hf,he⟩ := transition C N hp i ht s hs
  refine ⟨hf,?_,?_⟩
  · unfold f
    rw [he,N.tangent C i ht]
    exact (hp q s).2.comp (N.regular i t ht)
  · change pull (fderiv ℝ (P.coordinate q ∘ (c i).symm) t) (u (P.coordinate q ((c i).symm t))) =
      pull ((N.frames C).tangent (c i) t) (a ((c i).symm t))
    rw [he,← pull_comp,← hs,P.coordinate_apply,ha]

end Patch

open Bidegree OneOne
open scoped ComplexOrder

variable {r : ℕ} [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X]
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c} {ν : Measure X}
    {k : Kahler.Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)

/-- Metric and volume in the ANNS chart. Only the geometry of the background
form occurs here, independently of the arguments of the current. -/
structure MetricChart (k : Kahler.Background (H n) X) (ν : Measure X) (P : Patch n X)
    (q : P.R.space) where
  matrix : Lelong.domain P.h P.a q → Mat n
  positive : ∀ z, (matrix z).PosDef
  metric : ∀ z, (NormalCoordinates.form (fun _ : H n => matrix z) z.val).compContinuousLinearMap
    (P.tangent q z) = k.coeff (P.chartPoint q z) (P.chartPoint q z)
  measurable : Measurable (P.chartPoint q)
  volume_eq : ν.restrict (range (P.chartPoint q)) = Measure.map (P.chartPoint q)
    ((P.haar q).withDensity (fun z => ENNReal.ofReal ((2:ℂ)^n * (matrix z).det).re))

variable (N : Kahler.Domain (H n) c (id : X → X))
    (hd : ∀ v, (N.frames C).Derivative c (fun x => m.ev x v) (fun x => m.ev x (m.D.d v)))
    (hc : ∀ v, (N.frames C).Derivative c (Kahler.turn X (H n) (fun x => m.ev x v))
      (Kahler.scale • Kahler.turn X (H n) (fun x => m.ev x (m.D.dc v))))

include hd in
theorem field_exists (hp : P.Compatible) (q : P.R.space) (v : m.B) :
    ∃ w : Bidegree.Field (Scalar (Lelong.domain P.h P.a q)) n,
      ∀ z : Lelong.domain P.h P.a q, pull (P.tangent q z) (readForm w z) =
        m.ev (P.chartPoint q z) v := by
  let U := Lelong.domain P.h P.a q
  let S (z : U) := (LinearEquiv.ofBijective (P.tangent q z).toLinearMap
    (hp q z).2).toContinuousLinearEquiv
  let u (t : H n) := if h : t ∈ U then
      pull (S ⟨t,h⟩).symm.toContinuousLinearMap (m.ev (P.chartPoint q ⟨t,h⟩) v) else 0
  have he (z : U) : pull (P.tangent q z) (u z) = m.ev (P.chartPoint q z) v := by
    have hi : (S z).symm.toContinuousLinearMap.comp (P.tangent q z) =
        ContinuousLinearMap.id ℝ (H n) :=
      ContinuousLinearMap.ext fun t => (S z).symm_apply_apply t
    rw [show u z = _ from dite_eq_left z.property,pull_comp,hi,pull_id]
  obtain ⟨w,hw⟩ := Lecture.smooth_field_exists u
    (Patch.smooth_chart C N hp (hd v) (u := u) he)
  exact ⟨w,fun z => by rw [readForm,hw _ z.property,he]⟩

include hd hc in
theorem MetricChart.forms (hp : P.Compatible) (D : MetricChart k ν P q) :
    Nonempty (FormChart m P q) := by
  choose w hw using field_exists m N hd hp q
  refine ⟨⟨w,?_,?_,P.tangent q,hw,D.matrix,D.positive,?_,
    D.measurable,D.volume_eq⟩⟩
  · intro v
    apply evaluate_ext
    intro x hx
    apply Lecture.realize_injective n
    exact Patch.compare_derivative C N hp (u := readForm (w v))
      (v := readForm (d (direction _) (w v))) (w := readForm (w (m.D.d v)))
      (hd v) (hw v) (hw (m.D.d v)) (fun _ h => read_d _ h) ⟨x,hx⟩
  · intro v
    apply evaluate_ext
    intro x hx
    apply Lecture.realize_injective n
    apply pull_injective (Connection.J (H n)) (-(Connection.J (H n)))
      (by
        apply ContinuousLinearMap.ext
        intro u
        change Complex.I • -(Complex.I • u) = u
        rw [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg])
    apply (smul_right_inj Kahler.scale_ne).mp
    refine Patch.compare_derivative C N hp
      (u := Kahler.turn (H n) (H n) (readForm (w v)))
      (v := fun t => Kahler.scale • pull (Connection.J (H n))
        (readForm (dc (direction _) (w v)) t))
      (w := fun t => Kahler.scale • pull (Connection.J (H n)) (readForm (w (m.D.dc v)) t))
      (hc v) ?_ ?_ (fun _ h => read_dc _ h) ⟨x,hx⟩
    · intro z
      change Exterior.pull (P.tangent q z)
        (Exterior.pull (Connection.J (H n)) (readForm (w v) z)) = _
      rw [Patch.tangent_turn hp,hw]
      rfl
    · intro z
      rw [map_smul,Patch.tangent_turn hp,hw]
      rfl
  · intro z
    let S := (LinearEquiv.ofBijective (P.tangent q z).toLinearMap (hp q z).2).toContinuousLinearEquiv
    apply Lecture.realize_injective n
    apply pull_injective (P.tangent q z) S.symm.toContinuousLinearMap
      (ContinuousLinearMap.ext fun t => S.apply_symm_apply t)
    change Exterior.pull (P.tangent q z) (readForm (w m.Ω) z) = _
    rw [hw,m.kahler,Lecture.realize_matrix (fun _ : H n => D.matrix z) z.val,pull_put,D.metric]
    rfl

variable {I : Type} {W : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    {e : Equations Y L} {i : I} (F : Frame e i)

/-- Local inputs for the current, independent of any test form. -/
structure MetricData (k : Kahler.Background (H n) X) (ν : Measure X) where
  chart : ∀ q, MetricChart k ν F.patch q
  sources : ∀ P : Weil.Component F.patch.R,
    (Lelong.div F.patch.h F.f F.regular).val P ≠ 0 → Nonempty (Source F.patch.R P.val)

variable {F}

include hd hc in
theorem MetricData.forms (hp : F.patch.Compatible) (D : MetricData F k ν) :
    Nonempty (FormData m F) := by
  exact ⟨⟨fun q => Classical.choice (MetricChart.forms m N hd hc hp (D.chart q)),D.sources⟩⟩

end DivisorNeighborhoods.Trace.PL
