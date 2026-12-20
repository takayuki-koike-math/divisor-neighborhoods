module

public import Bridges.Normalized.FamilyQuotient
public import Bridges.Normalized.FamilyLift

/-!
# Product charts on the total space

Choose a strip lift near the representative of each point. Over this
lift the whole transverse disc is a single coordinate neighborhood.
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

abbrev Local := ChartSpace annulus

def box (t : ℂ) : Set Local :=
  {p | p.1.1 ∈ (ell t).source ∧ lift t p ∈ window}

theorem lift_cont {t : ℂ} {p : Local} (hp : p.1.1 ∈ (ell t).source) :
    ContinuousAt (lift t) p :=
  by
    have h : ContinuousAt (fun q : Local => q.1.1) p := continuousAt_fst.fst
    have he := ((ell t).continuousAt hp).comp (f := fun q : Local => q.1.1) h
    exact continuousAt_fst.snd.prodMk (he.prodMk continuousAt_snd)

theorem open_box (t : ℂ) : IsOpen (box t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h : ∀ᶠ q : Local in 𝓝 p, q.1.1 ∈ (ell t).source :=
    continuousAt_fst.fst.eventually ((ell t).open_source.eventually_mem hp.1)
  exact h.and ((lift_cont hp.1).eventually (open_window.eventually_mem hp.2))

theorem overlap {t u : ℂ} {p q : Local} (hp : p ∈ box t) (hq : q ∈ box u)
    (he : point (lift t p) = point (lift u q)) :
    p.1 = q.1 ∧ Crossing (ell t p.1.1) (ell u q.1.1) p.2 q.2 (p.1.2 : ℂ) := by
  obtain ⟨hs,hb,h⟩ := (point_eq hp.2 hq.2).mp he
  exact ⟨Prod.ext (((ell_proj t hp.1).symm.trans hb).trans (ell_proj u hq.1)) hs,h⟩

theorem injective_box (t : ℂ) : InjOn (point ∘ lift t) (box t) := by
  intro p hp q hq he
  obtain ⟨hb,h⟩ := overlap hp hq he
  refine Prod.ext hb ?_
  rw [hb] at h
  rcases h with h | h | h
  · exact h.2
  · linarith [h.1]
  · linarith [h.1]

theorem map_open_box (t : ℂ) : IsOpenMap ((box t).domRestrict (point ∘ lift t)) := by
  intro U hU
  change IsOpen (((point ∘ lift t) ∘ Subtype.val) '' U)
  rw [image_comp,image_comp]
  apply point_open
  · exact lift_open t _ ((open_box t).isOpenMap_subtypeVal _ hU) (by
      rintro _ ⟨p,_,rfl⟩
      exact p.property.1)
  · rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact p.property.2

instance : Nonempty ↥annulus := ⟨⟨_,circular 1⟩⟩

def rep (x : Total) : ↥window := (onto x).choose

def center (x : Total) := (rep x).val.2.1

def sheet (x : Total) : OpenPartialHomeomorph Total Local :=
  let t := center x
  (OpenPartialHomeomorph.ofContinuousOpenRestrict
    (injective_box t).toPartialEquiv
    (continuous_point.comp (show ContinuousOn (lift t) (box t) from
      fun _ h => (lift_cont h.1).continuousWithinAt) (fun _ hp => hp.2))
    (map_open_box t) (open_box t)).symm

theorem sheet_target (x : Total) : (sheet x).target = box (center x) := rfl

theorem sheet_inv (x : Total) : ((sheet x).symm : Local → Total) = point ∘ lift (center x) :=
  rfl

theorem cover (x : Total) : x ∈ (sheet x).source := by
  let r := (rep x).val
  let p : Local := ((squareProjection r.2.1,r.1),r.2.2)
  have he : lift (center x) p = r :=
    Prod.ext rfl (Prod.ext (ell_center (center x)).2 rfl)
  have hp : p ∈ box (center x) :=
    ⟨(ell_center _).1,by rw [he]; exact (rep x).property⟩
  have h : (sheet x).symm p = x := by
    rw [sheet_inv,Function.comp_apply,he,point_of (rep x).property]
    exact (onto x).choose_spec
  have hm := (sheet x).map_target hp
  rwa [h] at hm

theorem compare {i j x : Total} (hx : x ∈ (sheet i).source ∩ (sheet j).source) :
    (sheet i x).1 = (sheet j x).1 ∧
    Crossing (ell (center i) (sheet i x).1.1) (ell (center j) (sheet j x).1.1)
      (sheet i x).2 (sheet j x).2 ((sheet i x).1.2 : ℂ) :=
  overlap ((sheet i).map_source hx.1) ((sheet j).map_source hx.2)
    (((sheet i).left_inv hx.1).trans ((sheet j).left_inv hx.2).symm)

end DivisorNeighborhoods.Gamma.Family
