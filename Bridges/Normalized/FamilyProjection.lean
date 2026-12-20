module

public import Bridges.Normalized.FamilyFiber

/-!
# Projection to the elliptic curve in §3

On each entire fiber the first coordinate retracts onto the zero
section. Varying the first coordinate with the other two fixed
gives local holomorphic sections through every point.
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

variable {s : annulus}

def down (x : Level s) : Square := (charts.base x.val).1

theorem base_pair (x : Level s) : charts.base x.val = (down x,s) :=
  Prod.ext rfl (Subtype.ext ((projection_eq x).trans (congrArg Subtype.val x.property)))

theorem zero_param (p : Square × annulus) : param (charts.zero p) = p.2 := by
  apply Subtype.ext
  rw [← projection_eq,SuspensionCharts.projection,charts.base_zero]

def sectionAt (s : annulus) (a : Square) : Level s :=
  ⟨charts.zero (a,s),zero_param _⟩

theorem down_section (s : annulus) : Function.LeftInverse down (sectionAt s) :=
  fun a => congrArg Prod.fst (charts.base_zero (a,s))

theorem section_range (s : annulus) :
    range (sectionAt s) = Subtype.val ⁻¹' range charts.zero := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(a,s),rfl⟩
  · rintro ⟨p,hp⟩
    change charts.zero p = x.val at hp
    have he : (down x,s) = p := (base_pair x).symm.trans
      ((congrArg charts.base hp.symm).trans (charts.base_zero p))
    exact ⟨down x,Subtype.ext ((congrArg charts.zero he).trans hp)⟩

theorem down_point (s : annulus) (p : ℂ × ℂ) (h : p ∈ (data s).window) :
    down (slice s ((data s).point p)) = squareProjection p.1 := by
  rw [down,slice_point _ _ h]
  exact congrArg Prod.fst (base_of_point ((mem_window _ _).mpr h))

variable {A : Atlas (Level s)} {k : A.Pure 2}
    (hw : A.Regular charts.atlas Subtype.val)
    (hi : Immersive k charts.pure (Subtype.val : Level s → Total))

include hw in
theorem regular_down : A.Regular squareAtlas down := fun x =>
  (Atlas.fst squareAtlas (Atlas.line.openAtlas annulus) _).comp
    ((charts.regular_base _).comp (hw x))

include hw hi in
theorem retraction : SquareRetraction A (Subtype.val ⁻¹' range charts.zero) := by
  have hr : squareAtlas.Regular A (sectionAt s) := by
    intro a
    apply (level_embedding k hw hi).cancel.mp
    have hs : squareAtlas.RegularAt (Atlas.line.openAtlas annulus) (fun _ => s) a :=
      (Atlas.to_open_iff annulus _).mpr (Atlas.line_iff.mpr (Atlas.good_const (s : ℂ)))
    exact (charts.regular_zero _).comp ((Atlas.identity squareAtlas a).pair hs)
  exact ⟨down,sectionAt s,regular_down hw,
    AnalyticGeometry.SmoothLocus.section_embedding hr (regular_down hw) (down_section s),
    down_section s,section_range s⟩

include hw hi in
/-- A holomorphic right inverse to the projection germ at each point. -/
theorem local_section (x : Level s) :
    ∃ g : Square → Level s, g (down x) = x ∧ squareAtlas.RegularAt A g (down x) ∧
      down ∘ g =ᶠ[𝓝 (down x)] id := by
  let i := x.val
  let d := charts.sheet i
  let r (a : Square) : Local := ((a,s),(d i).2)
  have he : r (down x) = d i := Prod.ext (base_pair x).symm rfl
  have ht : r (down x) ∈ d.target := by rw [he]; exact d.map_source (cover i)
  have hs : squareAtlas.RegularAt (Atlas.line.openAtlas annulus) (fun _ => s) (down x) :=
    (Atlas.to_open_iff annulus _).mpr (Atlas.line_iff.mpr (Atlas.good_const (s : ℂ)))
  have hr : squareAtlas.RegularAt (SuspensionCharts.model annulus) r (down x) :=
    ((Atlas.identity squareAtlas _).pair hs).pair (Atlas.line_iff.mpr (Atlas.good_const _))
  let g (a : Square) : Level s :=
    if h : param (d.symm (r a)) = s then ⟨_,h⟩ else x
  have hg (a : Square) (h : r a ∈ d.target) : (g a).val = d.symm (r a) := by
    have hp : param (d.symm (r a)) = s := by
      apply Subtype.ext
      rw [← projection_eq,SuspensionCharts.projection,charts.base_symm (i := i) h]
    simp only [g,dite_eq_left hp]
  have hm := hr.1.eventually (d.open_target.eventually_mem ht)
  refine ⟨g,Subtype.ext ((hg _ ht).trans ?_),?_,?_⟩
  · rw [he]
    exact d.left_inv (cover i)
  · apply (level_embedding k hw hi).cancel.mp
    apply ((charts.backward (i := i) ht).comp hr).congr
    exact hm.mono fun a ha => (hg a ha).symm
  · filter_upwards [hm] with a ha
    change (charts.base (g a).val).1 = a
    rw [hg a ha,charts.base_symm (i := i) ha]

/-- Generator returns on the ANNS model identified by fiber_biholo. -/
theorem returns (s : annulus) :
    (data s).Holonomy (data s).first id ∧
    (data s).Holonomy (data s).second (poly s) :=
  (data s).holonomy_generators.2.2

end DivisorNeighborhoods.Gamma.Family
