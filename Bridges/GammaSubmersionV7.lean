module

public import Bridges.GammaHolonomyV7
public import Bridges.LectureDivisor
public import ANNS.ChapterIII.SubmersionForm
public import ANNS.ChapterIII.ComplexSubmanifold

/-!
# The two submersions in the proof of Lemma 3.1

In a slice chart of the divisor, complete the parameter and the normal
equation to holomorphic coordinates by ANNS III.2.7. The inner chart
uses the same parameter coordinate. These are the simultaneous charts
needed for the two flows near the compact set in v7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

namespace Projection
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {Y : Set X} {P : X → ℂ}

/-- For the map to the annulus, surjectivity is just nonvanishing of
one complex differential. -/
def Submersive {n : ℕ} (h : A.Pure n) (P : X → ℂ) : Prop :=
  ∀ x, fderiv ℂ (P ∘ (h.coord x).symm) (h.coord x x) ≠ 0

private theorem change {n : ℕ} {h : A.Pure n} (hp : ∀ x, A.Good P x)
    (hs : Submersive h P) {x : X} {c : OpenPartialHomeomorph X (H n)}
    (hc : A.Admits ⟨n,c⟩) (hx : x ∈ c.source) :
    fderiv ℂ (P ∘ c.symm) (c x) ≠ 0 := by
  intro he
  let e := h.coord x
  have hv : x ∈ e.source := h.mem x
  have hf : AnalyticAt ℂ (P ∘ c.symm) (c x) := (Atlas.good_iff hc hx).mp (hp x)
  have hu : AnalyticAt ℂ (c ∘ e.symm) (e x) :=
    ((h.admitted x).transition hc hv hx).2
  have hh : e.symm (e x) = x := e.left_inv hv
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [hh] using (e.continuousAt_symm (e.map_source hv)).tendsto
  have hq : P ∘ e.symm =ᶠ[𝓝 (e x)] (P ∘ c.symm) ∘ (c ∘ e.symm) := by
    filter_upwards [ht.eventually (c.open_source.eventually_mem hx)] with z hz
    simp only [Function.comp_apply,c.left_inv hz]
  have hr : DifferentiableAt ℂ (P ∘ c.symm) ((c ∘ e.symm) (e x)) := by
    rw [Function.comp_apply,hh]; exact hf.differentiableAt
  apply hs x
  change fderiv ℂ (P ∘ e.symm) (e x) = 0
  rw [hq.fderiv_eq,fderiv_comp _ hr hu.differentiableAt,Function.comp_apply,hh,he,
    ContinuousLinearMap.zero_comp]

private theorem onto {n : ℕ} {L : H n →L[ℂ] ℂ} (h : L ≠ 0) : Function.Surjective L := by
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext h')
  intro w
  exact ⟨(w / L v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩

private def normal : H 3 →L[ℂ] ℂ := ContinuousLinearMap.proj 2

/-- The last coordinate vanishes on the divisor, while the parameter
has nonzero derivative along it. Hence this pair has full rank. -/
private theorem pair_onto {L : H 3 →L[ℂ] ℂ}
    (h : L.comp (Slice.incl 2 1) ≠ 0) : Function.Surjective (L.prod normal) := by
  rintro ⟨u,v⟩
  let z : H 3 := ![0,0,v]
  obtain ⟨w,hw⟩ := onto h (u - L z)
  have h₀ : normal (Slice.incl 2 1 w) = 0 :=
    congrFun (Slice.last_incl (m := 2) (r := 1) w) 0
  change L (Slice.incl 2 1 w) = _ at hw
  refine ⟨Slice.incl 2 1 w + z,Prod.ext ?_ ?_⟩
  · change L _ = u
    rw [map_add,hw,sub_add_cancel]
  · change normal _ = v
    rw [map_add,h₀,zero_add]; rfl

private theorem slice_derivative (hs : IsSubmanifold A Y) (hy : hs.atlas.Pure 2)
    (hp : ∀ x, A.Good P x) (hr : Submersive hy (P ∘ Subtype.val))
    (y : Y) (a : Slice.Frame A y 2 1) :
    (fderiv ℂ (P ∘ a.e.symm) 0).comp (Slice.incl 2 1) ≠ 0 := by
  let f := P ∘ a.e.symm
  have hf : AnalyticAt ℂ f 0 := by
    rw [← a.zero]
    exact (Atlas.good_iff a.admitted a.mem).mp (hp y)
  have he : (P ∘ Subtype.val) ∘ a.chart.symm =ᶠ[𝓝 (a.chart y)] f ∘ Slice.incl 2 1 := by
    filter_upwards [a.chart.open_target.eventually_mem (a.chart.map_source a.here)] with z hz
    exact congrArg P (a.param_val hz)
  have hn := change (fun z : Y => (hp z).comp (hs.inclusion z)) hr
    (c := a.chart) (hs.admits a) a.here
  have hg : DifferentiableAt ℂ f (Slice.incl 2 1 0) := by
    rw [map_zero]; exact hf.differentiableAt
  rw [he.fderiv_eq,a.center,fderiv_comp _ hg (Slice.incl 2 1).differentiableAt,
    map_zero,(Slice.incl 2 1).hasFDerivAt.fderiv] at hn
  exact hn

/-- In the product description 𝒞 ≅ E × S these are the local sections
obtained by fixing the point of E and varying the annulus coordinate.
Only their germs along 𝒞 enter the proof. -/
def ParameterSections (hs : IsSubmanifold A Y) (hy : hs.atlas.Pure 2) (P : X → ℂ) : Prop :=
  ∀ y : Y, ∃ r : ℂ → Y, r (P y) = y ∧ ContinuousAt r (P y) ∧
    AnalyticAt ℂ (hy.coord y ∘ r) (P y) ∧ ∀ᶠ t in 𝓝 (P y), P (r t) = t

theorem ParameterSections.submersive {hs : IsSubmanifold A Y} {hy : hs.atlas.Pure 2}
    (s : ParameterSections hs hy P) (hp : ∀ x, A.Good P x) :
    Submersive hy (P ∘ Subtype.val) := by
  intro y hn
  obtain ⟨r,hr,hc,hd,he⟩ := s y
  let c := hy.coord y
  let f := (P ∘ Subtype.val) ∘ c.symm
  have hm : y ∈ c.source := hy.mem y
  have ha : AnalyticAt ℂ f (c y) :=
    (Atlas.good_iff (hy.admitted y) hm).mp ((hp y).comp (hs.inclusion y))
  have hg : DifferentiableAt ℂ f ((c ∘ r) (P y)) := by
    rw [Function.comp_apply,hr]
    exact ha.differentiableAt
  have eq : f ∘ (c ∘ r) =ᶠ[𝓝 (P y)] id := by
    filter_upwards [hc.eventually (c.open_source.eventually_mem (hr.symm ▸ hm)),he]
      with t ht ht'
    simp only [f,Function.comp_apply,c.left_inv ht,ht',id_eq]
  have hq := eq.fderiv_eq (𝕜 := ℂ)
  change fderiv ℂ f (c y) = 0 at hn
  rw [fderiv_comp _ hg hd.differentiableAt,Function.comp_apply,hr,hn,
    ContinuousLinearMap.zero_comp,fderiv_id] at hq
  exact zero_ne_one (congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hq)

/-- ANNS III.2.7 applied to the pair (π−π(y), normal equation). -/
theorem adapted (h : A.Pure 3) (hs : IsSubmanifold A Y) (hy : hs.atlas.Pure 2)
    (hp : ∀ x, A.Good P x) (hr : Submersive hy (P ∘ Subtype.val)) (y : Y) :
    ∃ a : Slice.Frame A y 2 1, ∀ x ∈ a.e.source, a.e x 1 = P x - P y := by
  obtain ⟨m,r,⟨a⟩⟩ := hs.local_model y
  obtain ⟨hm,hr'⟩ := hs.dimension_eq a a.here
  have hm' : m = 2 := hm.symm.trans (hy y)
  have hd := a.dimension
  rw [h y] at hd
  have he : r = 1 := by omega
  clear hm hr'
  subst m r
  let f := P ∘ a.e.symm
  have hf : AnalyticAt ℂ f 0 := by
    rw [← a.zero]
    exact (Atlas.good_iff a.admitted a.mem).mp (hp y)
  let e : (ℂ × ℂ) ≃L[ℂ] H 2 := (ContinuousLinearEquiv.piFinTwo ℂ (fun _ => ℂ)).symm
  let g := fun z => e (f z - P y,normal z)
  have hg : AnalyticAt ℂ g 0 :=
    (e.analyticAt _).comp ((hf.sub analyticAt_const).prod (normal.analyticAt _))
  have ht : Function.Surjective (fderiv ℂ g 0) := by
    have hd := e.hasFDerivAt.comp (0 : H 3)
      ((hf.differentiableAt.hasFDerivAt.sub_const (P y)).prodMk normal.hasFDerivAt)
    rw [show fderiv ℂ g 0 = _ from hd.fderiv]
    exact e.surjective.comp (pair_onto (slice_derivative hs hy hp hr y a))
  have hg₀ : g 0 = 0 := by
    have h₀ : f 0 = P y := by
      rw [← a.zero,show f _ = _ from Function.comp_apply ..,a.e.left_inv a.mem]
    change e (f 0 - P y,normal 0) = 0
    rw [h₀,sub_self,map_zero]
    exact map_zero e
  have hD : a.e.target ∈ 𝓝 0 := a.e.open_target.mem_nhds
    (a.zero ▸ a.e.map_source a.mem)
  obtain ⟨m,hm,φ,h₀,_,hz,hφ,hφ',hl⟩ := Slice.submersion_form hg ht hg₀ hD
  have hm' : m = 1 := by omega
  subst m
  let c := a.e.trans φ
  have hn (x : X) : c x 2 = a.e x 2 := congrFun (hl (a.e x)) 1
  refine ⟨⟨c,a.admitted.post hφ hφ',⟨a.mem,?_⟩,?_,?_⟩,?_⟩
  · show a.e y ∈ φ.source
    rwa [a.zero]
  · change φ (a.e y) = 0
    rw [a.zero,hz]
  · intro x hx
    rw [a.locus x hx.1]
    have ha : Slice.last 2 1 (a.e x) = Slice.last 2 1 (c x) := by
      funext i
      fin_cases i
      exact (hn x).symm
    rw [ha]
  · intro x hx
    have hb : c x 1 = f (a.e x) - P y := congrFun (hl (a.e x)) 0
    unfold f at hb
    rw [Function.comp_apply,a.e.left_inv hx.1] at hb
    exact hb

/-- Ordinary submersion coordinates inside any prescribed open set. -/
theorem parameter (h : A.Pure 3) {U : Set X} (ho : IsOpen U)
    (hp : ∀ x, A.Good P x) (hr : Submersive h P) {x : X} (hx : x ∈ U) :
    ∃ c : OpenPartialHomeomorph X (H 3), A.Admits ⟨3,c⟩ ∧ x ∈ c.source ∧
      c.source ⊆ U ∧ ∀ z ∈ c.source, c z 2 = P z - P x := by
  let c := h.coord x
  let f := P ∘ c.symm
  let e : ℂ ≃L[ℂ] H 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let g := fun z => e (f z - P x)
  have hc : x ∈ c.source := h.mem x
  have hf : AnalyticAt ℂ f (c x) := (Atlas.good_iff (h.admitted x) hc).mp (hp x)
  have hg : AnalyticAt ℂ g (c x) := (e.analyticAt _).comp (hf.sub analyticAt_const)
  have ht : Function.Surjective (fderiv ℂ g (c x)) := by
    have hd := e.hasFDerivAt.comp (c x) (hf.differentiableAt.hasFDerivAt.sub_const (P x))
    rw [show fderiv ℂ g (c x) = _ from hd.fderiv]
    exact e.surjective.comp (onto (hr x))
  have h₀ : g (c x) = 0 := by
    simp only [g,f,Function.comp_apply,c.left_inv hc,sub_self,map_zero]
  have hD : c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    (c.continuousAt_symm (c.map_source hc)).preimage_mem_nhds
      (ho.mem_nhds (by rwa [c.left_inv hc]))
  obtain ⟨m,hm,φ,hz,hsub,_,hφ,hφ',hl⟩ := Slice.submersion_form hg ht h₀ hD
  have hm' : m = 2 := by omega
  subst m
  refine ⟨c.trans φ,(h.admitted x).post hφ hφ',⟨hc,hz⟩,?_,?_⟩
  · intro z hu
    have hw : c.symm (c z) ∈ U := hsub hu.2
    rwa [c.left_inv hu.1] at hw
  · intro z hu
    have hw : φ (c z) 2 = f (c z) - P x := congrFun (hl (c z)) 0
    unfold f at hw
    rw [Function.comp_apply,c.left_inv hu.1] at hw
    exact hw

/- Reorder the centered ANNS coordinates and add the parameter value. -/
private def nearOrder : H 3 ≃L[ℂ] (ℂ × H 2) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z 1,![z 0,z 2])
    invFun := fun p => ![p.2 0,p.1,p.2 1]
    map_add' := by
      intro x y; exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)
    map_smul' := by
      intro c x; exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)
    left_inv := by intro z; funext i; fin_cases i <;> rfl
    right_inv := by intro p; exact Prod.ext rfl (by funext i; fin_cases i <;> rfl) }

private def farOrder : H 3 ≃L[ℂ] (ℂ × H 2) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z 2,![z 0,z 1])
    invFun := fun p => ![p.2 0,p.2 1,p.1]
    map_add' := by
      intro x y; exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)
    map_smul' := by
      intro c x; exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)
    left_inv := by intro z; funext i; fin_cases i <;> rfl
    right_inv := by intro p; exact Prod.ext rfl (by funext i; fin_cases i <;> rfl) }

private def innerOrder : H 2 ≃L[ℂ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z 1,z 0)
    invFun := fun p => ![p.2,p.1]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := by intro z; funext i; fin_cases i <;> rfl
    right_inv := fun _ => rfl }

private def shift {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : H n ≃L[ℂ] E) (p : E) : H n ≃ₜ E :=
  e.toHomeomorph.trans (Homeomorph.addRight p)

private theorem smooth {n : ℕ} (h : A.Pure n) {c : OpenPartialHomeomorph X (H n)}
    (hc : A.Admits ⟨n,c⟩) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (e : H n ≃L[ℂ] E) (p : E) :
    letI := h.charted
    let r := c.transHomeomorph (shift e p)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,E) ∞ r r.source ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,H n) ∞ r.symm r.target := by
  let := h.charted
  let := h.complex ∞
  let := Gluing.real_manifold (H n) X
  have hmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ X :=
    IsManifold.subset_maximalAtlas ((h.mem_atlas).mpr hc)
  have hf : ContDiff ℝ ∞ (shift e p) := by
    change ContDiff ℝ ∞ (fun x => e x + p)
    exact (e.contDiff.restrict_scalars ℝ).add contDiff_const
  have hg : ContDiff ℝ ∞ (shift e p).symm := by
    change ContDiff ℝ ∞ (e.symm ∘ fun x => x + -p)
    exact (e.symm.contDiff.restrict_scalars ℝ).comp (contDiff_id.add contDiff_const)
  exact ⟨hf.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hmax),
    (contMDiffOn_symm_of_mem_maximalAtlas hmax).comp hg.contMDiff.contMDiffOn
      (fun _ hx => hx)⟩

/-- The two submersions of v7 give the simultaneous charts used for
lifting the parameter directions. Away from the divisor choose the
chart disjoint from it. -/
theorem simultaneous (h : A.Pure 3) (hs : IsSubmanifold A Y) (hy : hs.atlas.Pure 2)
    (hp : ∀ x, A.Good P x) (hx : Submersive h P)
    (hr : Submersive hy (P ∘ Subtype.val)) (hne : Y.Nonempty) :
    letI := h.charted
    letI := hy.charted
    AdaptedCharts Y P := by
  let := h.charted
  let := hy.charted
  intro x
  by_cases hxy : x ∈ Y
  · let y : Y := ⟨x,hxy⟩
    obtain ⟨a,ha⟩ := adapted h hs hy hp hr y
    obtain ⟨hc,hc'⟩ := smooth h a.admitted nearOrder (P x,0)
    obtain ⟨hd,hd'⟩ := smooth hy (hs.admits a) innerOrder (P x,0)
    refine ⟨_,a.mem,hc,hc',?_,_,rfl,hd,hd',?_⟩
    · intro z hz
      change P z = a.e z 1 + P y
      rw [ha z hz,sub_add_cancel]
    · intro z hz
      have h₀ : a.e z 2 = 0 := congrFun ((a.locus z hz).mp z.property) 0
      refine Prod.ext rfl ?_
      change (![a.e z 0,a.e z 2] : H 2) + 0 = ![a.e z 0 + 0,0]
      rw [h₀,add_zero,add_zero]
  · obtain ⟨c,hc,hz,hsub,he⟩ := parameter h hs.closed.isOpen_compl hp hx hxy
    obtain ⟨hf,hg⟩ := smooth h hc farOrder (P x,0)
    obtain ⟨y,hy'⟩ := hne
    let d := ((hy.coord ⟨y,hy'⟩).transHomeomorph innerOrder.toHomeomorph).restrOpen
      ∅ isOpen_empty
    have hd : d.source = ∅ := inter_empty _
    have ht : d.target = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have h := d.map_target hw
      rw [hd] at h
      exact h
    refine ⟨_,hz,hf,hg,?_,d,?_,by rw [hd]; exact contMDiffOn_empty,
      by rw [ht]; exact contMDiffOn_empty,?_⟩
    · intro z hu
      change P z = c z 2 + P x
      rw [he z hu,sub_add_cancel]
    · rw [hd,eq_comm]
      exact eq_empty_iff_forall_notMem.mpr fun z hu => hsub hu z.property
    · rw [hd]
      exact fun _ hu => False.elim hu


variable {Z : Type} [TopologicalSpace Z] {B : Atlas Z} {j : Z → X}

/-- Rank two for the holomorphic inclusion of a fiber. -/
def Immersive (k : B.Pure 2) (h : A.Pure 3) (j : Z → X) : Prop :=
  ∀ u, Function.Injective (fderiv ℂ (h.coord (j u) ∘ j ∘ (k.coord u).symm) (k.coord u u))

private theorem immersion_change {k : B.Pure 2} {h : A.Pure 3} (hj : B.Regular A j)
    (hi : Immersive k h j) {c : OpenPartialHomeomorph X (H 3)}
    (hc : A.Admits ⟨3,c⟩) {u : Z} (hu : j u ∈ c.source) :
    Function.Injective (fderiv ℂ (c ∘ j ∘ (k.coord u).symm) (k.coord u u)) := by
  let d := k.coord u
  let e := h.coord (j u)
  let f := c ∘ j ∘ d.symm
  have hd : u ∈ d.source := k.mem _
  have ha : j u ∈ e.source := h.mem _
  have hf : AnalyticAt ℂ f (d u) :=
    ((Atlas.coordinates (k.admitted u) hc hd hu).mp (hj u)).2
  have ht : AnalyticAt ℂ (e ∘ c.symm) (c (j u)) :=
    (hc.transition (h.admitted (j u)) hu ha).2
  have he : f (d u) = c (j u) := by simp only [f,Function.comp_apply,d.left_inv hd]
  have hg : DifferentiableAt ℂ (e ∘ c.symm) (f (d u)) := by rw [he]; exact ht.differentiableAt
  have hl : Tendsto (j ∘ d.symm) (𝓝 (d u)) (𝓝 (j u)) := by
    apply (hj u).1.tendsto.comp
    simpa only [d.left_inv hd] using (d.continuousAt_symm (d.map_source hd)).tendsto
  have heq : e ∘ j ∘ d.symm =ᶠ[𝓝 (d u)] (e ∘ c.symm) ∘ f := by
    filter_upwards [hl.eventually (c.open_source.eventually_mem hu)] with z hz
    exact congrArg e (c.left_inv hz).symm
  have hi' : Function.Injective (fderiv ℂ (e ∘ j ∘ d.symm) (d u)) := hi u
  rw [heq.fderiv_eq,fderiv_comp _ hg hf.differentiableAt] at hi'
  exact fun v w hv => hi' (congrArg (fderiv ℂ (e ∘ c.symm) (f (d u))) hv)

/-- In the parameter coordinates, the other two entries restrict to a
holomorphic chart on the fiber. Its rank follows from the constant
parameter and injectivity of the differential of the inclusion. -/
theorem fiber_chart (k : B.Pure 2) (h : A.Pure 3) (hj : B.Regular A j)
    (hi : Immersive k h j) {c : OpenPartialHomeomorph X (H 3)}
    (hc : A.Admits ⟨3,c⟩) {u : Z} (hu : j u ∈ c.source)
    {z₀ : ℂ} (hp : ∀ z, j z ∈ c.source → c (j z) 2 = z₀) :
    ∃ d : OpenPartialHomeomorph Z (H 2), B.Admits ⟨2,d⟩ ∧ u ∈ d.source ∧
      ∀ᶠ v in 𝓝 u, Slice.first 2 1 (c (j v)) = d v := by
  let e := k.coord u
  let f := c ∘ j ∘ e.symm
  let g := Slice.first 2 1 ∘ f
  have hx : u ∈ e.source := k.mem _
  have hf : AnalyticAt ℂ f (e u) :=
    ((Atlas.coordinates (k.admitted u) hc hx hu).mp (hj u)).2
  have hg : AnalyticAt ℂ g (e u) := ((Slice.first 2 1).analyticAt _).comp hf
  have hi' : Function.Injective (fderiv ℂ f (e u)) := immersion_change hj hi hc hu
  have ht : Tendsto (j ∘ e.symm) (𝓝 (e u)) (𝓝 (j u)) := by
    apply (hj u).1.tendsto.comp
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  have he : normal ∘ f =ᶠ[𝓝 (e u)] fun _ => z₀ := by
    filter_upwards [ht.eventually (c.open_source.eventually_mem hu)] with z hz
    exact hp _ hz
  have h₀ : normal.comp (fderiv ℂ f (e u)) = 0 := by
    rw [← (normal.hasFDerivAt.comp _ hf.differentiableAt.hasFDerivAt).fderiv,
      he.fderiv_eq,fderiv_const_apply]
  have hin : Function.Injective (fderiv ℂ g (e u)) := by
    rw [show fderiv ℂ g (e u) = _ from
      ((Slice.first 2 1).hasFDerivAt.comp _ hf.differentiableAt.hasFDerivAt).fderiv]
    intro v w hv
    apply hi'
    apply (Slice.blocks 2 1).injective
    refine Prod.ext hv ?_
    funext i
    fin_cases i
    change (normal.comp (fderiv ℂ f (e u))) v = (normal.comp (fderiv ℂ f (e u))) w
    rw [h₀]; rfl
  obtain ⟨b,U,V,hs,_,_,_,hb⟩ := Biholomorphic.local_inverse hg
    ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℂ g (e u)).toLinearMap) rfl).mp hin⟩ univ_mem univ_mem
  refine ⟨e.trans hb.homeo,(k.admitted u).post (φ := hb.homeo) hb.forward hb.backward,
    ⟨hx,hs⟩,?_⟩
  filter_upwards [e.open_source.eventually_mem hx] with v hv
  change _ = Slice.first 2 1 (c (j (e.symm (e v))))
  rw [e.left_inv hv]

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}
    {W : ∀ z, Atlas (F z)}

/-- The tube before restriction is embedded over the unit circle.
Its open fibers lie in a common open subset of the threefold. -/
theorem fiberAtlas (h : A.Pure 3) (k : ∀ z, (W z).Pure 2) (hp : ∀ x, A.Good P x)
    (hx : Submersive h P) (M : TubeMap T Y) (U : Set X) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ P ⁻¹' {(z : ℂ)})
    (hj : ∀ z, (W z).Regular A (M.total z))
    (hi : ∀ z, Immersive (k z) h (M.total z)) :
    letI := h.charted
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    Nonempty (M.FiberAtlas P) := by
  let := h.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z) := fun z => (k z).complex ⊤
  refine ⟨⟨U,ho,he,?_⟩⟩
  intro z x
  let a := M.total z x
  have hp' (y : Circle) (u : F y) : P (M.total y u) = y := by
    have h' : M.total y u ∈ Set.range (M.total y) := ⟨u,rfl⟩
    rw [he] at h'
    exact h'.2
  obtain ⟨c,hc,ha,_,hπ⟩ := parameter h isOpen_univ hp hx (mem_univ a)
  obtain ⟨hc₁,hc₂⟩ := smooth h hc farOrder (P a,0)
  refine ⟨_,ha,hc₁,hc₂,?_⟩
  intro y u hu
  obtain ⟨d,hd,hu',heq⟩ := fiber_chart (k y) h (hj y) (hi y) hc hu
    (z₀ := (y : ℂ) - P a) (fun v hv => (hπ _ hv).trans (by rw [hp']))
  refine ⟨d,IsManifold.subset_maximalAtlas (((k y).mem_atlas).mpr hd),hu',?_⟩
  filter_upwards [heq,((hj y u).1.eventually (c.open_source.eventually_mem hu))] with v hv hv'
  refine Prod.ext ?_ ?_
  · change c (M.total y v) 2 + P a = (y : ℂ)
    rw [hπ _ hv',sub_add_cancel,hp']
  · change (![c (M.total y v) 0,c (M.total y v) 1] : H 2) + 0 = d v
    rw [add_zero,← hv]
    funext i
    fin_cases i <;> rfl

end Projection

variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {A : Atlas X} {Y : Set X} {P : X → ℂ}
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K} {W : ∀ z, Atlas (F z)}

open Projection

/-- Theorem 1.2 from the holomorphic submersion π, parameter sections
on the smooth divisor and holomorphic immersions of the open fibers.
The divisor of v7 is reduced. Its equations and overlap functions are
chosen by ANNS III.2.64 through WeilFrames. The simultaneous charts
and the moving fiber charts are consequences of the rank conditions. -/
theorem theorem_1_2_of_submersions (h : A.Pure 3) (hs : IsSubmanifold A Y)
    (hy : hs.atlas.Pure 2) (k : ∀ z, (W z).Pure 2) (hp : ∀ x, A.Good P x)
    (hx : Submersive h P) (s : ParameterSections hs hy P)
    (hY : ∃ D : AnalyticGeometry.Weil.Divisor A.object, AnalyticGeometry.Weil.Effective D ∧
      (∀ C, D.val C ≠ 0 → D.val C = 1) ∧ AnalyticGeometry.Weil.support D = Y)
    (M : TubeMap T Y) (U : Set X) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ P ⁻¹' {(z : ℂ)})
    (hj : ∀ z, (W z).Regular A (M.total z))
    (hi : ∀ z, Immersive (k z) h (M.total z)) :
    letI := h.charted
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    ∀ (finiteType flat : Circle → Prop)
      (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop),
    (∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z) →
    (∀ z, finiteType z → LocalLineTube (T.curve z)) →
    (∀ z, finiteType z → UedaExpressions (T.curve z)) →
    (∀ z, ¬ TorsionNormal z → ¬ finiteType z) →
    (∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ T.curve z ⊆ V ∧
      ∀ U, Candidate (T.radial z) StrongBoundary U → ¬ closure U ⊆ V) →
    (∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z) →
    (∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (T.radial z) (pshOn z)) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      ClassGamma finiteType flat z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)} := by
  let := h.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let := h.complex ∞
  let := hy.charted
  let := hy.complex ∞
  let := Gluing.real_manifold (H 2) Y
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z) := fun z => (k z).complex ⊤
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H 3) X
  obtain ⟨B⟩ := fiberAtlas h k hp hx M U ho he hj hi
  have hne : Y.Nonempty := by
    let : T2Space K := M.embedding.t2Space
    let : ∀ z, T2Space (F z) := fun z => (T.embedding z).t2Space
    obtain ⟨u,hu⟩ := (T.square 1).geometry.2.nonempty
    exact ⟨M.total 1 u,(M.zero _).mpr hu⟩
  obtain ⟨D,hd,_,hD⟩ := hY
  let C := Lecture.WeilFrames.choose A hd
  have eqn : Equations Y (C.frames.bundle h) := by
    rw [← hD]
    exact C.frames.equations h
  exact theorem_1_2_of_tangent_lifts C.cover eqn M B
    (simultaneous h hs hy hp hx (s.submersive hp) hne)

end DivisorNeighborhoods.Gamma
