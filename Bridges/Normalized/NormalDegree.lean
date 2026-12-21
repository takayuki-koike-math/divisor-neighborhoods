module

public import Bridges.Normalized.TubeNormal
public import Bridges.LineDescent
public import ANNSUedaBridge.SuspensionDegree
public import ANNS.ChapterIII.PicardContinuousAtlas
public import ANNS.ChapterIII.CurveIndexFormula
public import ANNS.ChapterIII.PicardIntegerInvariant

/-!
# The normal degree of the selected elliptic curve

The normal coordinates on the open tube are the pullback of the strip
coordinates. Evaluate their Chern class on the curve of the example.
For the holomorphic degree, glue these very same transition functions
on the induced complex curve and use the ANNS degree on its Picard group.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry Filter Set Projection
open ANNS.ChapterIV.Suspension
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.ContinuousAtlas
open ANNS.SimplicialStars ANNS.ChapterIII.SurfaceDegree
open ANNS.CousinData TopologicalSpace
open scoped Manifold ContDiff Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5400

namespace NormalCoordinates
variable {Y : Type} [TopologicalSpace Y] (A : ComplexGeometry.Atlas Y)
    (c : Cocycle ℂ Y ℂˣ)

abbrev patch (i : ℂ) : Opens Y := ⟨c.U i,c.isOpen_U i⟩

def good : Prop :=
  ∀ a b x, x ∈ c.U a → x ∈ c.U b → A.Good (fun y => (c.transition a b y : ℂ)) x

def entry (h : good A c) (a b : ℂ) {V : Opens Y} (ha : V ≤ patch c a) (hb : V ≤ patch c b) :
    A.Ring V :=
  A.ofGood V (fun y => (c.transition a b y : ℂ)) fun x hx => h a b x (ha hx) (hb hx)

theorem entry_mul (h : good A c) (a b d : ℂ) {V : Opens Y} (ha : V ≤ patch c a) (hb : V ≤ patch c b)
    (hd : V ≤ patch c d) :
    entry A c h a b ha hb * entry A c h b d hb hd = entry A c h a d ha hd :=
  Subtype.ext (funext fun p => congrArg Units.val (c.cocycle a b d p.val
    (ha p.property) (hb p.property) (hd p.property)))

theorem entry_inv (h : good A c) (a b : ℂ) {V : Opens Y} (ha : V ≤ patch c a) (hb : V ≤ patch c b) :
    entry A c h a b ha hb * entry A c h b a hb ha = 1 :=
  (entry_mul A c h a b a ha hb ha).trans
    (Subtype.ext (funext fun p => congrArg Units.val (c.transition_self a (ha p.property))))

def system (h : good A c) : Lecture.Line.System A.object.space.toRingedSpace where
  I := ℂ
  U := patch c
  cover := top_unique fun x _ => Opens.mem_iSup.mpr (c.cover x)
  unit a b _ ha hb := ⟨entry A c h a b ha hb,entry A c h b a hb ha,
    entry_inv A c h a b ha hb,entry_inv A c h b a hb ha⟩
  res _ _ _ _ _ _ _ := rfl
  law a b d _ ha hb hd := Units.ext (entry_mul A c h a b d ha hb hd)

variable [T2Space Y] [SecondCountableTopology Y]

private theorem transition (h : good A c) (a b : ℂ) (x : Y) (ha : x ∈ c.U a) (hb : x ∈ c.U b) :
    (Picard.cocycle (example_2_31_i A.manifold) (system A c h).atlas).transition a b x =
      c.transition a b x := by
  apply Units.ext
  refine (Picard.transition _ _ _ _ _ ha hb).trans ?_
  rw [Lecture.Line.System.transition]
  exact Atlas.value (A := A) (entry A c h a b (V := patch c a ⊓ patch c b)
    inf_le_left inf_le_right) ⟨x,ha,hb⟩

private theorem identifies [CompactSpace Y] (h : good A c) :
    Picard.c1 (example_2_31_i A.manifold) (Descent.ofData (system A c h).atlas) =
      chern (X := TopCat.of Y) c := by
  let R := A.object
  let : T2Space R.space := inferInstanceAs (T2Space Y)
  let : ParacompactSpace R.space := inferInstanceAs (ParacompactSpace Y)
  let H := example_2_31_i A.manifold
  let B := (system A c h).atlas
  refine (Picard.c1_presentation H B (Descent.ofData_cech B)).trans ?_
  apply (chern_eq_iff_gauge (X := TopCat.of Y) _ _).mpr
  let D : Change (Picard.cocycle H B) c ℂ :=
    ⟨c.U,c.isOpen_U,c.cover,id,id,fun _ => Subset.rfl,fun _ => Subset.rfl,
      fun _ _ => 1,fun _ => continuousOn_const⟩
  apply gauge_of_change D
  intro a b x ha hb
  change (1 : ℂˣ) * (Picard.cocycle H B).transition a b x * 1⁻¹ = c.transition a b x
  rw [one_mul,inv_one,mul_one]
  exact transition A c h a b x ha hb

omit [T2Space Y] [SecondCountableTopology Y] in
theorem good_pull (S : Data) (hu : ‖S.μ‖ = 1) (f : C(Y,↥S.center)) :
    good A (S.normalCoordinates.pullback f) := by
  intro a b x ha hb
  let T := S.system hu
  let V := T.patches a ∩ T.patches b
  have hx : f x ∈ V := ⟨ha,hb⟩
  have ho : IsOpen V :=
    (S.normalCoordinates.isOpen_U a).inter (S.normalCoordinates.isOpen_U b)
  have hl := (IsLocallyConstant.iff_eventually_eq _).mp
    (T.normalCocycle.val a b).isLocallyConstant (⟨f x,hx⟩ : V)
  have he : ∀ᶠ y in 𝓝 (f x), (S.normalCoordinates.transition a b y : ℂ) =
      (S.normalCoordinates.transition a b (f x) : ℂ) := by
    rw [← nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)]
    apply (eventually_nhds_subtype_iff V ⟨f x,hx⟩ _).mp
    filter_upwards [hl] with w hw
    exact inv_injective ((S.normal_frame_inverse hu a b w).symm.trans
      ((congrArg (fun t : Circle => (t : ℂ)) hw).trans (S.normal_frame_inverse hu a b ⟨f x,hx⟩)))
  exact (Atlas.good_const (A := A) (x := x)
    (S.normalCoordinates.transition a b (f x) : ℂ)).congr
    (((f.continuous.continuousAt (x := x)).eventually he).mono fun _ hy => hy.symm)

/-- The normal transition functions are locally constant in the
unitary case and hence are units of the holomorphic structure sheaf. -/
def coordinateSystem (S : Data) (hu : ‖S.μ‖ = 1) (f : C(Y,↥S.center)) :
    Lecture.Line.System A.object.space.toRingedSpace :=
  system A _ (good_pull A S hu f)

/-- The holomorphic normal line on the given curve, glued with the
derivatives of the transverse changes of coordinates. -/
def line (S : Data) (hu : ‖S.μ‖ = 1) (f : C(Y,↥S.center)) : Picard.Classes A.object :=
  Descent.ofData (coordinateSystem A S hu f).atlas

theorem line_transition (S : Data) (hu : ‖S.μ‖ = 1) (f : C(Y,↥S.center))
    (a b : ℂ) (x : Y) (ha : f x ∈ S.patch a) (hb : f x ∈ S.patch b) :
    ((Picard.cocycle (example_2_31_i A.manifold)
      (coordinateSystem A S hu f).atlas).transition a b x : ℂ) =
      deriv (S.change (S.chart b (f x).val) (S.chart a (f x).val)) 0 := by
  unfold coordinateSystem
  rw [transition A _ (good_pull A S hu f) a b x ha hb]
  exact S.normal_derivative ha hb

theorem line_c1 [CompactSpace Y] (S : Data) (hu : ‖S.μ‖ = 1) (f : C(Y,↥S.center)) :
    Picard.c1 (example_2_31_i A.manifold) (line A S hu f) =
      chern (X := TopCat.of Y) (S.normalCoordinates.pullback f) :=
  identifies A _ (good_pull A S hu f)

theorem line_degree [CompactSpace Y] [ConnectedSpace Y] (p : A.Pure 1)
    (S : Data) (hu : ‖S.μ‖ = 1) (f : C(Y,↥S.center))
    (hz : chern (X := TopCat.of Y) (S.normalCoordinates.pullback f) = 0) :
    CurveIndex.algebraicDegree p (line A S hu f) = 0 := by
  apply CurveIndex.trivial_on_kernel (example_2_31_i A.manifold)
  exact (line_c1 A S hu f).trans hz

end NormalCoordinates

private theorem curve_atlas {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {C : Set X} (hr : SquareRetraction A C) :
    ∃ hs : IsSubmanifold A C, hs.atlas.Pure 1 := by
  obtain ⟨_,s,_,hs,_,rfl⟩ := hr
  let e := hs.biholo.symm
  exact ⟨hs.image,fun y => (e.dim_eq y).trans (square_pure (e.e y))⟩

open MarkedFiber
local notation "I" => 𝓘(ℂ,ℂ × ℂ)

/-- Degree by the first Chern class, ANNS III.2.141. The pair of
neighborhoods, the induced map and the transverse derivatives are
the same data as in the formula for the integral Chern class. -/
def NormalDegreeZero (z : Circle) [ChartedSpace (ℂ × ℂ) (Fiber z)] : Prop :=
  let S := model z
  let C := tubes.curve z
  letI : CompactSpace C := isCompact_iff_compactSpace.mp (tubes.square z).geometry.1
  ∃ e : OpenPartialHomeomorph (Fiber z) S.Surface,
    ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
    C ⊆ e.source ∧ S.center ⊆ e.target ∧
    (∀ x ∈ e.source, x ∈ C ↔ e x ∈ S.center) ∧
    ∃ f : C(↥C,↥S.center), (∀ x, (f x).val = e x.val) ∧
      let N := S.normalCoordinates.pullback f
      (∀ a b x, x ∈ N.U a → x ∈ N.U b →
        (N.transition a b x : ℂ) = deriv (S.change (S.chart b (e x.val)) (S.chart a (e x.val))) 0) ∧
      ∀ {ι : Type} (T : Triangulation C ι) [LinearOrder T.Vertex]
        (o : SurfaceDegree.Orientation T.openStar),
        Picard.Curve.sheafDegree T o (chern (X := TopCat.of C) N) = 0

theorem NormalChernZero.normalDegreeZero {z : Circle} [ChartedSpace (ℂ × ℂ) (Fiber z)]
    (h : NormalChernZero z) : NormalDegreeZero z := by
  let : CompactSpace (tubes.curve z) := isCompact_iff_compactSpace.mp (tubes.square z).geometry.1
  obtain ⟨e,he,he',hC,hS,heq,f,hf,hd,hz⟩ := h
  refine ⟨e,he,he',hC,hS,heq,f,hf,hd,?_⟩
  intro ι T _ o
  exact (congrArg (Picard.Curve.sheafDegree T o) hz).trans (map_zero _)

/-- The ANNS holomorphic degree on the actual elliptic curve, with
no choice of triangulation or orientation required. -/
def NormalLineDegreeZero (z : Circle) [ChartedSpace (ℂ × ℂ) (Fiber z)]
    (A : ComplexGeometry.Atlas (Fiber z)) : Prop :=
  let S := model z
  let C := tubes.curve z
  letI : CompactSpace C := isCompact_iff_compactSpace.mp (tubes.square z).geometry.1
  letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp (tubes.square z).geometry.2
  letI : SecondCountableTopology (Fiber z) :=
    (inclusion.embedding.comp (tubes.embedding z)).secondCountableTopology
  ∃ hs : IsSubmanifold A C, ∃ p : hs.atlas.Pure 1,
    ∃ e : OpenPartialHomeomorph (Fiber z) S.Surface,
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      C ⊆ e.source ∧ S.center ⊆ e.target ∧
      (∀ x ∈ e.source, x ∈ C ↔ e x ∈ S.center) ∧
      ∃ f : C(↥C,↥S.center), (∀ x, (f x).val = e x.val) ∧
        let H := example_2_31_i hs.atlas.manifold
        let B := (NormalCoordinates.coordinateSystem hs.atlas S (MarkedFiber.unit z) f).atlas
        let L := NormalCoordinates.line hs.atlas S (MarkedFiber.unit z) f
        (∀ a b x, f x ∈ S.patch a → f x ∈ S.patch b →
          ((Picard.cocycle H B).transition a b x : ℂ) =
            deriv (S.change (S.chart b (e x.val)) (S.chart a (e x.val))) 0) ∧
        Picard.c1 H L = 0 ∧ CurveIndex.algebraicDegree p L = 0 ∧
        ∀ {ι : Type} (T : Triangulation C ι) [LinearOrder T.Vertex]
          (o : SurfaceDegree.Orientation T.openStar), Picard.Curve.degree T o H L = 0

theorem NormalChernZero.normalLineDegreeZero {z : Circle} [ChartedSpace (ℂ × ℂ) (Fiber z)]
    {A : ComplexGeometry.Atlas (Fiber z)} (h : NormalChernZero z)
    (hr : SquareRetraction A (tubes.curve z)) : NormalLineDegreeZero z A := by
  let : CompactSpace (tubes.curve z) := isCompact_iff_compactSpace.mp (tubes.square z).geometry.1
  let : ConnectedSpace (tubes.curve z) := isConnected_iff_connectedSpace.mp (tubes.square z).geometry.2
  let : SecondCountableTopology (Fiber z) :=
    (inclusion.embedding.comp (tubes.embedding z)).secondCountableTopology
  obtain ⟨hs,p⟩ := curve_atlas hr
  obtain ⟨e,he,he',hC,hS,heq,f,hf,_,hz⟩ := h
  have hc := (NormalCoordinates.line_c1 hs.atlas (model z) (MarkedFiber.unit z) f).trans hz
  refine ⟨hs,p,e,he,he',hC,hS,heq,f,hf,?_,hc,?_,?_⟩
  · intro a b x ha hb
    rw [← hf x]
    exact NormalCoordinates.line_transition hs.atlas (model z) (MarkedFiber.unit z) f a b x ha hb
  · exact NormalCoordinates.line_degree hs.atlas p (model z) (MarkedFiber.unit z) f hz
  · intro ι T _ o
    exact (Picard.Curve.degree_zero T o _ _).mpr hc

end DivisorNeighborhoods.Gamma.Family.Tubes
