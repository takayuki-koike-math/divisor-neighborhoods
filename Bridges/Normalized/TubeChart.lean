module

public import Bridges.Normalized.TubeAverage
public import Bridges.Normalized.TubeBase
public import Bridges.Normalized.TubeMap
public import Bridges.Normalized.TubeRay
public import Bridges.Normalized.TubeShrink

/-!
# The tubular coordinates used in the proof of Lemma 3.1

Pair the projection of the suspension with the averaged normal coordinate.
This gives a local inverse along the compact curve, hence one tubular chart
on a neighborhood of the whole zero section.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ChapterIV.SmoothCurve
open Set Filter Bundle
open scoped Bundle Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4500


variable {X : Type} [TopologicalSpace X] {C : Set X}

section
variable [ChartedSpace (H 2) X] [IsManifold 𝓘(ℂ,H 2) ∞ X] [T2Space X]
  [Nonempty X] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]

theorem assemble (r : X → C) (hr : ContMDiff 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ r)
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,H 2) ∞ (Subtype.val : C → X))
    (hf : ∀ b : C, r b.val = b) (hc : IsCompact C) (D : Coordinates C r) :
    LocalLineTube C := by
  let := Gluing.real_manifold ℂ C
  let N := normalBundle D.opened D.index D.member D.t
  let L := normalFrames D.opened D.index D.member D.t
  let d := frameChart D.opened D.index D.member D.t
  let F : X → TotalSpace ℂ N.Fiber := fun x => ⟨r x,D.w (D.index (r x)) x⟩
  have hF (b : C) (x : X) (hx : r x ∈ D.U (D.index b)) :
      (L.chart b (F x)).2 = D.w (D.index b) x :=
    (D.change _ _ x hx (D.member (r x))).symm
  have hzero (b : C) : F b.val = ⟨b,0⟩ := by
    obtain ⟨g,_,_,he⟩ := D.factor _ b (D.member b)
    have hz := ((D.u (D.index b)).locus b.val (D.sub _ b (D.member b))).mp b.property
    have hw := he.self_of_nhds
    rw [hz,zero_mul] at hw
    change (⟨r b.val,D.w (D.index (r b.val)) b.val⟩ : TotalSpace ℂ N.Fiber) = _
    rw [hf,hw]
  have hinj : InjOn F C := by
    intro x hx y hy h
    have he : r x = r y := congrArg (fun v : TotalSpace ℂ N.Fiber => v.1) h
    exact congrArg Subtype.val (((hf ⟨x,hx⟩).symm.trans he).trans (hf ⟨y,hy⟩))
  have hU (b : C) : ∀ᶠ x in 𝓝 b.val, r x ∈ D.U (D.index b) :=
    (hr b.val).continuousAt.eventually
      ((D.opened _).eventually_mem (by rw [hf]; exact D.member b))
  have hl (x : X) (hx : x ∈ C) : ∃ b : C, ∃ e : OpenPartialHomeomorph X (ℂ × ℂ),
      x ∈ e.source ∧ (∀ᶠ y in 𝓝 x, F y ∈ (d b).source ∧ e y = d b (F y)) ∧
      ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ e.symm z := by
    let b : C := ⟨x,hx⟩
    let j := D.index b
    let u := D.u j
    have hu : b.val ∈ u.V := D.sub j b (D.member b)
    have hv := u.isOpen.eventually_mem hu
    obtain ⟨e,hx',he,hs⟩ := local_pair r hr hi hf b u.f (D.w j)
      (hv.mono fun _ h => u.hol.contMDiffAt (u.isOpen.mem_nhds h))
      ((continuous_subtypeVal.continuousAt.eventually hv).mono fun q h =>
        (u.locus q.val h).mp q.property)
      (u.regular _ hu hx) (D.factor j b (D.member b))
    refine ⟨b,e,hx',?_,hs⟩
    have hb : r b.val ∈ (chartAt ℂ b).source := by rw [hf]; exact mem_chart_source _ _
    filter_upwards [he,hU b,(hr b.val).continuousAt.eventually
      ((chartAt ℂ b).open_source.eventually_mem hb)] with y hy hu' hy'
    exact ⟨⟨(L.chart b).mem_source.mpr hu',hy',mem_univ _⟩,
      hy.trans (Prod.ext rfl (hF b y hu').symm)⟩
  have : T2Space (TotalSpace ℂ N.Fiber) := by
    apply t2Space_iff_nhds.mpr
    intro x y hne
    have sep {Z : Type} [TopologicalSpace Z] [T2Space Z] (p : TotalSpace ℂ N.Fiber → Z)
        (hx : ContinuousAt p x) (hy : ContinuousAt p y) (h : p x ≠ p y) :
        ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, Disjoint U V := by
      obtain ⟨U,V,hu,hv,hx',hy',hd⟩ := t2_separation h
      exact ⟨p ⁻¹' U,hx (hu.mem_nhds hx'),p ⁻¹' V,hy (hv.mem_nhds hy'),hd.preimage p⟩
    let c := L.chart x.1
    have hx : x ∈ c.source := c.mem_source.mpr (L.at_base x.1)
    by_cases he : x.1 = y.1
    · have hy : y ∈ c.source := c.mem_source.mpr (he ▸ L.at_base x.1)
      exact sep c (c.toOpenPartialHomeomorph.continuousAt hx)
        (c.toOpenPartialHomeomorph.continuousAt hy)
        (fun h => hne (c.toOpenPartialHomeomorph.injOn hx hy h))
    exact sep (fun v => v.1) (c.continuousAt_proj hx)
      ((L.chart y.1).continuousAt_proj ((L.chart y.1).mem_source.mpr (L.at_base y.1))) he
  obtain ⟨P,hc',hp,hs⟩ := inverse_in_charts hc F hinj d hl
  have hP (b : C) : P b.val = ⟨b,0⟩ := (hp (hc' b.property)).symm.trans (hzero b)
  let := unitAtlas L
  refine ⟨N.Fiber,inferInstance,inferInstance,inferInstance,unitAtlas L,
    ⟨⟨L,P.symm,?_,?_,?_,?_⟩⟩⟩
  · intro b
    rw [← hP]
    exact P.map_source (hc' b.property)
  · intro b
    rw [← hP]
    exact P.left_inv (hc' b.property)
  · intro t u h
    obtain ⟨b,e,hb,hv,he,he'⟩ := hs _ h
    have ha := ray_chart D.opened D.index D.member D.t b t u hb
    apply ((he' _ hv).comp (t,u) ha).congr_of_eventuallyEq
    filter_upwards [(L.continuous_ray.continuousAt (x := (t,u))).eventually he] with p hp'
    exact hp'
  · intro b
    let j := D.index b
    let u := D.u j
    obtain ⟨g,hg,_,he⟩ := D.factor j b (D.member b)
    have hu := Patching.real_smooth
      (u.hol.contMDiffAt (u.isOpen.mem_nhds (D.sub _ b (D.member b))))
    have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
    apply (hm.contDiffAt.comp_contMDiffAt
      (hu.prodMk_space hg.self_of_nhds)).congr_of_eventuallyEq
    filter_upwards [P.open_source.eventually_mem (hc' b.property),hU b,he] with x hx hx' hx''
    change (L.chart b (P x)).2 = _
    rw [← hp hx,hF b x hx']
    exact hx''

end

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- The first-order system and the square retraction already present
on the suspended surface suffice to construct the local tube. -/
theorem localTube [T2Space X] {A : Atlas X}
    (k : A.Pure 2) (h : SquareRetraction A C) :
    letI := k.charted
    letI := k.complex ∞
    HasOrder C 1 → LocalLineTube C := by
  let := k.charted
  let := k.complex ∞
  intro h₁
  obtain ⟨cs,hm,r,hr,hi,hf⟩ := base k h
  obtain ⟨D⟩ := coordinates r hr.continuous hf (h.smooth k) h.compact h₁
  have : Nonempty X := by
    obtain ⟨p,s,_⟩ := h
    exact ⟨s 0⟩
  exact assemble r hr hi hf h.compact D

end DivisorNeighborhoods.Gamma.Tube
