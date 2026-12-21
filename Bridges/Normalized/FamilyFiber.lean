module

public import Bridges.Normalized.FamilyCharts

/-!
# Identification of the complex fibers in §3

The submersion gives a surface atlas on each level set. In the local
coordinates of that atlas the identification with ANNS IV.7 in
FamilySlice and its inverse are holomorphic.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

abbrev Level (s : annulus) := {x : Total // param x = s}

/-- The constructed base and the section of §3, with no tube data. -/
theorem threefold :
    (∀ z : Circle, (z : ℂ) ∈ annulus) ∧
    range charts.projection = (annulus : Set ℂ) ∧
    (∀ x, charts.atlas.Good charts.projection x) ∧
    Submersive charts.pure charts.projection ∧
    (curveFamily annulus).ProperEmbedding charts.atlas charts.zero ∧
    (∀ p, charts.base (charts.zero p) = p) ∧
    (∀ y : range charts.zero, charts.projection y = ((charts.product.e y).2 : ℂ)) := by
  refine ⟨circular,?_,charts.good_projection,charts.submersive,charts.embedding,
    charts.base_zero,charts.projection_product⟩
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    exact (charts.base x).2.property
  · intro ht
    refine ⟨charts.zero (0,⟨t,ht⟩),?_⟩
    rw [SuspensionCharts.projection,charts.base_zero]

theorem level (s : annulus) :
    ∃ A : Atlas (Level s), ∃ k : A.Pure 2, A.Regular charts.atlas Subtype.val ∧
      Immersive k charts.pure Subtype.val := by
  apply Projection.openFiber charts.pure charts.good_projection charts.submersive
    Topology.IsEmbedding.subtypeVal isOpen_univ (t := (s : ℂ))
  rw [univ_inter]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (projection_eq y).trans (congrArg Subtype.val y.property)
  · intro h
    exact ⟨⟨x,Subtype.ext ((projection_eq x).symm.trans h)⟩,rfl⟩

variable {s : annulus}

def coords (i : Total) (x : Level s) : ℂ × ℂ :=
  (ell (center i) (charts.base x.val).1,(sheet i x.val).2)

theorem coords_mem {i : Total} {x : Level s} (h : x.val ∈ (sheet i).source) :
    coords i x ∈ (data s).window := by
  apply (mem_window s _).mp
  rw [coords,charts.base_eq (i := i) h]
  exact ((sheet i).map_source h).2

theorem coords_inv {i : Total} {x : Level s} (h : x.val ∈ (sheet i).source) :
    (data s).point (coords i x) = (slice s).symm x := by
  apply (slice s).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [slice_point _ _ (coords_mem h)]
  have hs : (charts.base x).2 = s := Subtype.ext ((projection_eq x).trans
    (congrArg Subtype.val x.property))
  refine (congrArg (fun t => point (t,coords i x)) hs.symm).trans ?_
  rw [coords,charts.base_eq (i := i) h]
  exact (sheet i).left_inv h

theorem slice_center (s : annulus) (x : (data s).Surface) :
    (slice s x).val ∈ range charts.zero ↔ x ∈ (data s).center := by
  let y := slice s x
  have h := cover y.val
  have hc := (data s).point_center (coords_mem (x := y) h)
  rw [coords_inv h,show (slice s).symm y = x from (slice s).symm_apply_apply x] at hc
  exact ((patch y.val).locus h).trans hc.symm

variable {A : Atlas (Level s)} (k : A.Pure 2)
    (hw : A.Regular charts.atlas Subtype.val)

local notation "I" => 𝓘(ℂ,ℂ × ℂ)

include hw in
theorem coords_hol {i : Total} {x : Level s} (h : x.val ∈ (sheet i).source) :
    letI := k.charted
    letI := SurfaceModel.paired (Level s)
    ContMDiffAt I I ∞ (coords i) x := by
  let := k.charted
  let := SurfaceModel.paired (Level s)
  let a := squareProjection (center i)
  have hl : (charts.base x).1 ∈ (liftChart a).source := ((patch i).sub x h).2.2
  have hb := (Atlas.fst squareAtlas (Atlas.line.openAtlas annulus) _).comp
    ((charts.regular_base _).comp (hw x))
  have hr : squareAtlas.RegularAt Atlas.line (liftChart a) (charts.base x).1 :=
    Atlas.Descent.forward _ liftChart lift_mem translations (fun q => translations q a) hl
  have h₁ : A.Good (fun y => ell (center i) (charts.base y.val).1) x :=
    (Atlas.line_iff.mp (hr.comp (F := fun y : Level s => (charts.base y.val).1) hb)).add
      (Atlas.good_const (shift (center i)).val)
  have h₂ : A.Good (fun y => (sheet i y.val).2) x :=
    Atlas.line_iff.mp ((Atlas.snd (curveFamily annulus) Atlas.line _).comp
      ((charts.forward (i := i) h).comp (hw x)))
  exact (MarkedFiber.good_coord k h₁).prodMk_space (MarkedFiber.good_coord k h₂)

include hw in
theorem inverse_hol :
    letI := k.charted
    letI := SurfaceModel.paired (Level s)
    ContMDiff I I ∞ (slice s).symm := by
  let := k.charted
  let := SurfaceModel.paired (Level s)
  intro x
  have h := cover x.val
  apply (((data s).point_hol (coords_mem (x := x) h)).comp x
    (coords_hol k hw (x := x) h)).congr_of_eventuallyEq
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    ((sheet x.val).open_source.eventually_mem h)] with y hy
  exact (coords_inv (x := y) hy).symm


variable (hi : Immersive k charts.pure (Subtype.val : Level s → Total))

include hw hi in
theorem level_embedding : Atlas.Embedding A charts.atlas (Subtype.val : Level s → Total) := by
  refine ⟨fun y => ?_,Topology.IsEmbedding.subtypeVal⟩
  exact (Atlas.immersionAt_iff (hw y) (k.admitted y) (charts.pure.admitted y.val)
    (k.mem y) (charts.pure.mem y.val)).mpr (hi y)

include hw hi in
/-- Inserting the parameter in a lifted chart gives the inclusion
of the ANNS surface as a complex level set. -/
theorem insert_hol {i : Total} {x : Level s} (h : x.val ∈ (sheet i).source) :
    letI := k.charted
    letI := SurfaceModel.paired (Level s)
    ContMDiffAt I I ∞ (slice s ∘ (data s).point) (coords i x) := by
  let := k.charted
  let := SurfaceModel.paired (Level s)
  let a := squareProjection (center i)
  let t := (shift (center i)).val
  let l := liftChart a
  let r (p : ℂ × ℂ) : Local := ((l.symm (p.1 - t),s),p.2)
  let p := coords i x
  have hs : (charts.base x).2 = s := Subtype.ext ((projection_eq x).trans
    (congrArg Subtype.val x.property))
  have hl : (charts.base x).1 ∈ l.source := ((patch i).sub x h).2.2
  have he : p.1 - t = l (charts.base x).1 :=
    add_sub_cancel_right (l (charts.base x).1) t
  have hp : p.1 - t ∈ l.target := he.symm ▸ l.map_source hl
  have hr : r p = sheet i x.val := by
    unfold r
    rw [he,l.left_inv hl]
    have hb : ((charts.base x).1,s) = charts.base x := Prod.ext rfl hs.symm
    exact Prod.ext (hb.trans (charts.base_eq (i := i) h)) rfl
  let e := SurfaceModel.e
  let q := e.symm p
  have hq : e q = p := e.apply_symm_apply p
  have ht : r (e q) ∈ (sheet i).target := by rw [hq,hr]; exact (sheet i).map_source h
  have hg := (charts.backward (i := i) ht).comp (F := r ∘ e)
    (MarkedFiber.insert_regular a s t (p := p) hp)
  apply MarkedFiber.regular_pair k
  apply (level_embedding k hw hi).cancel.mp
  apply hg.congr
  have htend : Tendsto e (𝓝 q) (𝓝 p) := by rw [← hq]; exact e.continuous.continuousAt
  have hm : ∀ᶠ y : ℂ × ℂ in 𝓝 p, y.1 - t ∈ l.target :=
    (show ContinuousAt (fun y : ℂ × ℂ => y.1 - t) p from
      continuousAt_fst.sub continuousAt_const).eventually (l.open_target.eventually_mem hp)
  filter_upwards [htend.eventually hm,htend.eventually
    ((data s).open_window.eventually_mem (coords_mem (x := x) h))] with y hy hy'
  change point (lift (center i) (r (e y))) = (slice s ((data s).point (e y))).val
  rw [slice_point _ _ hy']
  change point (s,l (l.symm ((e y).1 - t)) + t,(e y).2) = _
  rw [l.right_inv hy,sub_add_cancel]

include hw hi in
theorem forward_hol :
    letI := k.charted
    letI := SurfaceModel.paired (Level s)
    ContMDiff I I ∞ (slice s) := by
  let := k.charted
  let := SurfaceModel.paired (Level s)
  intro y
  let x := slice s y
  let p := coords x.val x
  let S := data s
  have hp : p ∈ S.window := coords_mem (x := x) (cover x.val)
  have he : S.point p = y := (coords_inv (x := x) (cover x.val)).trans
    ((slice s).symm_apply_apply y)
  have hy : y ∈ (S.chart p.1).source := by
    rw [← he]
    exact (S.chart p.1).map_target (S.box_self hp)
  have hc : S.chart p.1 y = p := by rw [← he]; exact S.chart_point (S.box_self hp)
  have hf : ContMDiffAt I I ∞ (slice s ∘ S.point) (S.chart p.1 y) := by
    rw [hc]
    exact insert_hol k hw hi (x := x) (cover x.val)
  apply (hf.comp y ((S.chart_hol _ y hy).contMDiffAt
    ((S.chart _).open_source.mem_nhds hy))).congr_of_eventuallyEq
  filter_upwards [(S.chart _).open_source.eventually_mem hy] with z hz
  exact congrArg (slice s) (S.point_chart hz).symm

/-- The actual fiber with its induced complex structure, the ANNS
suspension on the common disc and the identification of their curves. -/
theorem fiber_biholo (s : annulus) :
    ∃ B : Atlas (Level s), ∃ k : B.Pure 2, B.Regular charts.atlas Subtype.val ∧
      Immersive k charts.pure Subtype.val ∧
      letI := k.charted
      letI := SurfaceModel.paired (Level s)
      ContMDiff I I ∞ (slice s) ∧ ContMDiff I I ∞ (slice s).symm ∧
        ∀ x, (slice s x).val ∈ range charts.zero ↔ x ∈ (data s).center := by
  obtain ⟨B,b,hr,hm⟩ := level s
  exact ⟨B,b,hr,hm,forward_hol b hr hm,inverse_hol b hr,slice_center s⟩

end DivisorNeighborhoods.Gamma.Family
