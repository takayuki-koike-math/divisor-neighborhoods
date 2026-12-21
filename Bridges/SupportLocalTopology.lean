module

public import Bridges.TraceRealSupport
public import Mathlib.Analysis.Convex.Contractible

/-! # Local contractibility from chartwise retractions

For each neighborhood on the support, the inclusion of a smaller
neighborhood factors through an open ball in an ambient chart. The
retraction need only be continuous in a neighborhood of the center.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace

open Set Filter _root_.Metric
open scoped Topology

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set X}

/-- A local retraction in coordinates gives a null-homotopic inclusion.
The smaller neighborhood itself need not be contractible. -/
theorem lc_of_local_chart_retraction
    (h : ∀ x ∈ Y, ∃ (e : OpenPartialHomeomorph X E) (r : E → E),
      x ∈ e.source ∧ ContinuousAt r (e x) ∧
      (∀ᶠ z in 𝓝 (e x), ContinuousAt r z ∧ r z ∈ e.target ∧
        e.symm (r z) ∈ Y ∧ (e.symm z ∈ Y → r z = z))) :
    LocallyContractibleSpace Y := by
  intro x U hU
  obtain ⟨e,r,hx,hr,hl⟩ := h x.val x.property
  have hfix : r (e x.val) = e x.val :=
    hl.self_of_nhds.2.2.2 (by rw [e.left_inv hx]; exact x.property)
  rw [nhds_subtype_eq_comap] at hU
  obtain ⟨O,hO,hsub⟩ := Filter.mem_comap.mp hU
  have he : ContinuousAt (e.symm ∘ r) (e x.val) :=
    (e.symm.continuousAt hl.self_of_nhds.2.1).comp hr
  have hO' : ∀ᶠ z in 𝓝 (e x.val), e.symm (r z) ∈ O := by
    apply he.eventually
    simpa only [Function.comp_apply,hfix,e.left_inv hx] using (show ∀ᶠ y in 𝓝 x.val, y ∈ O from hO)
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hl.and hO')
  let B := ball (e x.val) ε
  let V : Set Y := {y | y.val ∈ e.source ∧ e y.val ∈ B}
  have hV : V ∈ 𝓝 x := by
    have h₁ : {y : Y | y.val ∈ e.source} ∈ 𝓝 x :=
      (continuous_subtypeVal.tendsto x) (e.open_source.mem_nhds hx)
    have h₂ : {y : Y | e y.val ∈ B} ∈ 𝓝 x :=
      (((e.continuousAt hx).comp continuous_subtypeVal.continuousAt) (ball_mem_nhds _ hε))
    exact inter_mem h₁ h₂
  have hbig (z : B) : (⟨e.symm (r z.val), (hB z.property).1.2.2.1⟩ : Y) ∈ U :=
    hsub (hB z.property).2
  let g : C(B,U) := ⟨fun z => ⟨⟨_,(hB z.property).1.2.2.1⟩,hbig z⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (e.symm.continuousAt (hB z.property).1.2.1).comp (f := fun t : B => r t.val)
      ((hB z.property).1.1.comp continuous_subtypeVal.continuousAt)⟩
  let f : C(V,B) := ⟨fun y => ⟨e y.val.val,y.property.2⟩, by
    refine Continuous.subtype_mk ?_ _
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (e.continuousAt y.property.1).comp (f := fun t : V => t.val.val)
      (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt⟩
  have hid (y : V) : (g (f y)).val = y.val := by
    apply Subtype.ext
    change e.symm (r (e y.val.val)) = y.val.val
    have h' := e.left_inv y.property.1
    rw [(hB y.property.2).1.2.2.2 (by rw [h']; exact y.val.property),h']
  have hvu : V ⊆ U := by
    intro y hy
    have hy' := (g (f ⟨y,hy⟩)).property
    rw [hid] at hy'
    exact hy'
  refine ⟨V,hvu,hV,?_⟩
  have hi : ContinuousMap.inclusion hvu = g.comp f :=
    ContinuousMap.ext fun y => Subtype.ext (hid y).symm
  let : ContractibleSpace B :=
    (convex_ball _ _).contractibleSpace ⟨_,mem_ball_self hε⟩
  rw [hi]
  exact ((id_nullhomotopic B).comp_left f).comp_right g

/-- A retraction onto the germ of the zero set of a nonnegative
real-analytic function in the coordinate space. -/
def AnalyticZeroRetracts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ {a : E} {f : E → ℝ}, AnalyticAt ℝ f a → f a = 0 → (∀ x, 0 ≤ f x) →
    ∃ r : E → E, ∀ᶠ x in 𝓝 a, ContinuousAt r x ∧ f (r x) = 0 ∧ (f x = 0 → r x = x)

open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry Lecture
open scoped Manifold ContDiff

variable {n : ℕ} [T2Space X] [SecondCountableTopology X] {A : ComplexGeometry.Atlas X}

private theorem analytic_normSq {f : H n → ℂ} {x : H n} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℝ (fun z => Complex.normSq (f z)) x := by
  have hr : AnalyticAt ℝ f x := h.restrictScalars
  have hre := (Complex.reCLM.analyticAt _).comp hr
  have him := (Complex.imCLM.analyticAt _).comp hr
  simp only [Complex.normSq_apply]
  exact (hre.mul hre).add (him.mul him)

/-- In each chart, use the squared modulus of the local divisor equation.
Its zero set is the reduced support, irrespective of multiplicities. -/
theorem support_lc (p : A.Pure n) (D : Weil.Divisor A.object) (hd : Weil.Effective D)
    (hr : AnalyticZeroRetracts (H n)) : LocallyContractibleSpace (supportOf A D) := by
  let := p.charted
  let := p.complex ∞
  let W := WeilFrames.choose A hd
  let L := W.frames.bundle p
  let d := W.frames.equations p
  apply lc_of_local_chart_retraction (E := H n)
  intro x hx
  let e := chartAt (H n) x
  have he : x ∈ e.source := mem_chart_source _ _
  have hw : x ∈ W.frames.W x := W.mem x
  let f := fun z : H n => Complex.normSq (d.w x (e.symm z))
  have ha : AnalyticAt ℝ f (e x) := analytic_normSq (d.analytic he hw)
  have heq (z : H n) (hz : e.symm z ∈ W.frames.W x) :
      f z = 0 ↔ e.symm z ∈ supportOf A D :=
    Complex.normSq_eq_zero.trans (d.support x (e.symm z) hz).symm
  have hzero : f (e x) = 0 := by
    apply (heq _ (by rw [e.left_inv he]; exact hw)).mpr
    rwa [e.left_inv he]
  obtain ⟨r,h⟩ := hr ha hzero (fun _ => Complex.normSq_nonneg _)
  have h0 := h.self_of_nhds
  have hv : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ W.frames.W x := by
    apply (e.open_target.eventually_mem (e.map_source he)).and
    exact (e.symm.continuousAt (e.map_source he)).eventually
      ((L.isOpen x).eventually_mem (by rw [e.left_inv he]; exact hw))
  have hv' : ∀ᶠ z in 𝓝 (e x), r z ∈ e.target ∧ e.symm (r z) ∈ W.frames.W x :=
    h0.1.eventually (by rw [h0.2.2 hzero]; exact hv)
  refine ⟨e,r,he,h0.1,?_⟩
  filter_upwards [h,hv,hv'] with z hz hwz hwr
  exact ⟨hz.1,hwr.1,(heq _ hwr.2).mp hz.2.1,fun hy => hz.2.2 ((heq _ hwz.2).mpr hy)⟩

end DivisorNeighborhoods.Trace
