module

public import Bridges.Normalized.DiskSmooth
public import Bridges.Normalized.DiskAtlas

/-!
# One radius for the family over the annulus in §3

The squared norm of the canonical section is used later. Here the
radius only chooses the outer boundary of the tubes. It is computed
in a smooth transverse coordinate whose changes preserve the norm.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

/-- The factor 32 identifies the chosen transverse disc with the unit disc. -/
def radial (p : Raw) : ℝ := 32 * ‖normal p.2.1 p.1 p.2.2‖

theorem radial_rel {p q : ↥window} (h : Rel p.val q.val) :
    radial p.val = radial q.val := by
  have hs : p.val.1 = q.val.1 := h.1
  unfold radial
  rw [← hs,norm_cross p.property.1 q.property.1 h.2.2]

def radius : Total → ℝ :=
  Quotient.lift (s := relation) (fun p => radial p.val) (fun _ _ h => radial_rel h)

theorem radius_point {r : Raw} (hr : r ∈ window) : radius (point r) = radial r := by
  rw [point_of hr]
  rfl

theorem continuous_radius : Continuous radius := by
  apply quotient.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : Continuous (fun x : ↥window => ((x.val.2.1,(x.val.1 : ℂ)),x.val.2.2)) :=
    (continuous_subtypeVal.snd.fst.prodMk
      (continuous_subtypeVal.comp continuous_subtypeVal.fst)).prodMk continuous_subtypeVal.snd.snd
  have hd := (normal_smooth p.val.2.1 p.val.1 p.val.2.2).continuousAt.comp
    (f := fun x : ↥window => ((x.val.2.1,(x.val.1 : ℂ)),x.val.2.2)) hc.continuousAt
  exact continuousAt_const.mul hd.norm

/-- The common open restriction before taking the individual fibers. -/
def domain : Set Total := {x | radius x < 1}

theorem open_domain : IsOpen domain := isOpen_lt continuous_radius continuous_const

def chartCoord (i x : Total) : ℂ :=
  normal (ell (center i) (sheet i x).1.1) (sheet i x).1.2 (sheet i x).2

theorem radius_sheet {i x : Total} (h : x ∈ (sheet i).source) :
    radius x = 32 * ‖chartCoord i x‖ := by
  have hm : sheet i x ∈ box (center i) := (sheet i).map_source h
  exact (congrArg radius ((sheet i).left_inv h).symm).trans (radius_point hm.2)

theorem zero_iff (x : Total) : x ∈ range charts.zero ↔ radius x = 0 := by
  have h := cover x
  have hw : (sheet x x).2 ∈ disc := ((sheet x).map_source h).2.2
  have hz : (0 : ℂ) ∈ disc := by simp [disc]
  rw [(patch x).locus h,radius_sheet h]
  change (sheet x x).2 = 0 ↔ 32 * ‖chartCoord x x‖ = 0
  simp only [mul_eq_zero,OfNat.ofNat_ne_zero,false_or,norm_eq_zero,chartCoord]
  have he : normal (ell (center x) (sheet x x).1.1) (sheet x x).1.2 0 = 0 := by
    simp [normal]
  exact ⟨fun e => by rw [e,he], fun e => normal_inj _ _ hw hz (e.trans he.symm)⟩

theorem chart_cont {i x : Total} (h : x ∈ (sheet i).source) :
    ContinuousAt (chartCoord i) x := by
  have hd := (sheet i).continuousAt h
  have he := ((ell (center i)).continuousAt ((sheet i).map_source h).1).comp
    (f := fun y => (sheet i y).1.1) hd.fst.fst
  let g (y : Total) := ((ell (center i) (sheet i y).1.1,((sheet i y).1.2 : ℂ)),(sheet i y).2)
  have hc : ContinuousAt g x :=
    (he.prodMk (continuous_subtypeVal.continuousAt.comp
      (f := fun y => (sheet i y).1.2) hd.fst.snd)).prodMk hd.snd
  exact (normal_smooth _ (sheet i x).1.2 _).continuousAt.comp (f := g) hc

def unitParam (z : Circle) : annulus := ⟨(z : ℂ),circular z⟩

theorem unit_cont : Continuous unitParam := continuous_subtypeVal.subtype_mk _

/-- The closed tubes over the unit circle in the parameter space. -/
abbrev Closed := {x : Total // ‖charts.projection x‖ = 1 ∧ radius x ≤ 1}

def foot (x : Closed) : Base :=
  ((charts.base x).1,⟨charts.projection x,by
    change charts.projection x ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]; exact x.property.1⟩)

def length (x : Closed) := radius x.val

theorem foot_cont : Continuous foot :=
  ((charts.regular_base.continuous.comp continuous_subtypeVal).fst).prodMk
    (((continuous_iff_continuousAt.mpr (fun x => (charts.good_projection x).continuousAt)).comp
      continuous_subtypeVal).subtype_mk _)

theorem foot_eq (x : Closed) : ((foot x).1,unitParam (foot x).2) = charts.base x.val := rfl

theorem proj_eq_unit (x : Closed) : param x.val = unitParam (foot x).2 :=
  Subtype.ext (projection_eq x).symm

theorem foot_param {x : Closed} {z : Circle} : (foot x).2 = z ↔ param x.val = unitParam z :=
  ⟨fun h => (proj_eq_unit x).trans (congrArg unitParam h),
    fun h => Subtype.ext ((projection_eq x).trans (congrArg Subtype.val h))⟩

end DivisorNeighborhoods.Gamma.Family.Tubes
