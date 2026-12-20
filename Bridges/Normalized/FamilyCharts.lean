module

public import Bridges.Normalized.FamilyCoordinates
public import Bridges.Normalized.FamilySlice

/-!
# The marked threefold of §3

Descend the elliptic and parameter coordinates. At a seam, use the
locally constant displacement of the lifts to select the transition.
The resulting charts have the period labels used in StripMarking.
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

theorem normal {i j x : Total} (hx : x ∈ (sheet i).source ∩ (sheet j).source) :
    SuspensionChange (fun p => (sheet j ((sheet i).symm p)).2) (sheet i x) := by
  let e := (sheet i).symm.trans (sheet j)
  have h : sheet i x ∈ e.source := ⟨(sheet i).map_source hx.1,by
    change (sheet i).symm (sheet i x) ∈ (sheet j).source
    rw [(sheet i).left_inv hx.1]; exact hx.2⟩
  have hi : sheet i x ∈ box (center i) := h.1
  have hj : e (sheet i x) ∈ box (center j) := (sheet j).map_source h.2
  refine suspension_change (fun q => ell (center i) q.1.1)
    (fun q => ell (center j) (e q).1.1) _ ?_ ?_ ?_
  · exact ((ell (center i)).continuousAt hi.1).comp
      (f := fun q : Local => q.1.1) continuousAt_fst.fst
  · exact ((ell (center j)).continuousAt hj.1).comp
      (f := fun q : Local => (e q).1.1) (e.continuousAt h).fst.fst
  · filter_upwards [e.open_source.eventually_mem h] with q hq
    exact (overlap (t := center i) (u := center j) (p := q) (q := e q) hq.1
      ((sheet j).map_source hq.2) ((sheet j).left_inv hq.2).symm).2

theorem base_of_point {r : Raw} (hr : r ∈ window) :
    (sheet (point r) (point r)).1 = (squareProjection r.2.1,r.1) := by
  let i := point r
  let p := sheet i i
  have hp : p ∈ box (center i) := (sheet i).map_source (cover i)
  have k := (point_eq hp.2 hr).mp ((sheet i).left_inv (cover i))
  exact Prod.ext ((ell_proj _ hp.1).symm.trans k.2.1) k.1

theorem at_zero {i : Total} {p : Local} (h : p ∈ (sheet i).target) :
    (p.1,0) ∈ (sheet i).target :=
  ⟨h.1,h.2.1,show (0:ℂ) ∈ disc by simp [disc]⟩

theorem zero_cover (p : Square × annulus) : ∃ i, (p,0) ∈ (sheet i).target := by
  obtain ⟨t,ht,he⟩ := strip_lift p.1
  let r : Raw := (p.2,t,0)
  have hr : r ∈ window := ⟨ht,show (0:ℂ) ∈ disc by simp [disc]⟩
  have hb : (sheet (point r) (point r)).1 = p :=
    (base_of_point hr).trans (Prod.ext he rfl)
  have h := at_zero ((sheet (point r)).map_source (cover _))
  rw [hb] at h
  exact ⟨_,h⟩

theorem zero_glue (p : Square × annulus) (i j : Total)
    (hi : (p,0) ∈ (sheet i).target) (hj : (p,0) ∈ (sheet j).target) :
    (sheet i).symm (p,0) = (sheet j).symm (p,0) := by
  have e := (ell_proj (center i) hi.1).trans (ell_proj (center j) hj.1).symm
  exact (point_eq hi.2 hj.2).mpr ⟨rfl,e,zero_crossing hi.2.1 hj.2.1 e _⟩

def charts : SuspensionCharts Total annulus where
  sheet := sheet
  cover := cover
  agree _ _ _ h := (compare h).1
  normal _ _ _ h := normal h
  zero_cover := zero_cover
  zero_glue := zero_glue

theorem projection_eq (x : Total) : charts.projection x = (param x : ℂ) := by
  obtain ⟨r,rfl⟩ := onto x
  rw [← point_of r.property,param_point r.property]
  exact congrArg (fun p : Square × annulus => (p.2 : ℂ)) (base_of_point r.property)

def patch (i : Total) : PeriodPatch charts where
  V := (sheet i).source
  opened := (sheet i).open_source
  sheet := i
  a := squareProjection (center i)
  shift := shift (center i)
  sub x hx := by
    have ht := (sheet i).map_source hx
    refine ⟨hx,?_⟩
    rw [charts.base_eq (i := i) hx]
    exact ⟨at_zero ht,ht.1⟩

theorem patch_lift {i x : Total} (h : x ∈ (sheet i).source) :
    (patch i).lift x = ell (center i) (sheet i x).1.1 := by
  unfold PeriodPatch.lift
  rw [charts.base_eq (i := i) h]
  rfl

def marking : PeriodMarking charts where
  J := Total
  patch := patch
  cover x _ := mem_iUnion.mpr ⟨x,cover x⟩
  strip i x hx := by
    rw [patch_lift hx]
    have h : ell (center i) (sheet i x).1.1 ∈ (MarkedFiber.model 1).strip :=
      ((sheet i).map_source hx).2.1
    simpa [Data.strip,MarkedFiber.periods] using h
  overlap i j x hx := by
    dsimp only
    rw [patch_lift hx.1,patch_lift hx.2,SuspensionCharts.projection,charts.base_eq (i := i) hx.1]
    exact (compare hx).2

end DivisorNeighborhoods.Gamma.Family
