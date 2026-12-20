module

public import Bridges.FlatScalarsV7
public import Bridges.FlatReducedV7
public import Bridges.FlatRetractionV7
public import Bridges.FlatFrameIsoV7

/-!
# Restriction of the unitary flat extension to Y

In the chosen flat frames the restriction of the new cocycle is the
original one. Pass from values to sections on the reduced support, then
identify the sheaves by the identity in those frames (v7, lines 288–295).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Line.Unitary
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 6200

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} (h : A.Pure n) {Y : Set X} (hy : AnalyticSubset A.object Y)

/-- Express the endpoint in the carrier of the zero-th neighborhood. -/
def onCenter (r : Retraction Y) : Retraction (Neighborhood.ideal A Y 0).support where
  domain := r.domain
  inside := (Neighborhood.support hy 0).le.trans r.inside
  map x := Neighborhood.pt hy 0 (r.map x)
  cont := (continuous_subtypeVal.comp r.cont).subtype_mk _
  fixed := by
    intro p
    exact Subtype.ext (congrArg (Subtype.val : Y → X) (r.fixed (Neighborhood.back hy 0 p)))

variable {M : Modules.Mod (Neighborhood.ideal A Y 0).object.space.toRingedSpace}
    (u : SpaceBundle.Flat.Structure (Neighborhood.ideal A Y 0).object M 1) (r : Retraction Y)

abbrev patches : u.frames.I → Set X := (onCenter hy r).patch u.frames.U

theorem neighborhood : (⋃ i, patches hy u r i) = (r.domain : Set X) :=
  (onCenter hy r).union u.frames.U u.frames.cover

theorem patches_open (i : u.frames.I) : IsOpen (patches hy u r i) :=
  (onCenter hy r).opened u.frames.U i

theorem patches_cover : Y ⊆ ⋃ i, patches hy u r i := by
  rw [neighborhood]
  exact r.inside

def extend : Ueda.Flat.Cocycle (patches hy u r) :=
  (onCenter hy r).pull u.frames.U (phase u)

variable [T2Space X]

abbrev systemOfFlat {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : Y ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V) : System (Frames.space (Neighborhood.ideal A Y 0)) :=
  let F := ofLine h (flatLine h ho b)
  F.system (Neighborhood.ideal A Y 0) (F.covers_power hy hc 0)

theorem transition_value {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : Y ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V)
    (i j : I) {T : Opens (Neighborhood.ideal A Y 0).base}
    (hi : T ≤ (systemOfFlat h hy ho hc b).U i)
    (hj : T ≤ (systemOfFlat h hy ho hc b).U j) (p : T) :
    (Neighborhood.ideal A Y 0).object.value (U := T) p
      ((systemOfFlat h hy ho hc b).atlas.g i j hi hj) =
      b.toComplex V i j p.val.val := by
  let F := ofLine h (flatLine h ho b)
  let W := F.U i ⊓ F.U j
  have k : T ≤ (Neighborhood.ideal A Y 0).pre W := fun _ hx => ⟨hi hx,hj hx⟩
  rw [System.transition]
  exact (value_res (R := (Neighborhood.ideal A Y 0).object) k
    ((Neighborhood.ideal A Y 0).restriction W (F.g i j)) p).trans
    (center_value (A := A) (Y := Y) W (F.g i j) ⟨p.val,k p.property⟩)

abbrev restricted := systemOfFlat h hy (patches_open hy u r)
  (patches_cover hy u r) (extend hy u r)

theorem trace_open (i : u.frames.I) : (restricted h hy u r).U i = u.frames.U i :=
  SetLike.ext fun y => (onCenter hy r).slice u.frames.U i y

variable [SecondCountableTopology X]

theorem trace_transition (i j : u.frames.I) {T : Opens (Neighborhood.ideal A Y 0).base}
    (hi : T ≤ (restricted h hy u r).U i) (hj : T ≤ (restricted h hy u r).U j) :
    (restricted h hy u r).atlas.g i j hi hj =
      u.frames.line.atlas.g i j (hi.trans (trace_open h hy u r i).le)
        (hj.trans (trace_open h hy u r j).le) := by
  apply center_ext (A := A) (Y := Y) hy (T := T)
  intro p
  exact (transition_value h hy (patches_open hy u r) (patches_cover hy u r)
    (extend hy u r) i j hi hj p).trans
      (((onCenter hy r).agrees u.frames.U (phase u) i j p.val (hi p.property)
        (hj p.property)).trans (phase_apply u i j (hi.trans (trace_open h hy u r i).le)
          (hj.trans (trace_open h hy u r j).le) p))

/-- The extension identifies with the original sheaf in the given flat frames. -/
def restrictionIso :
    onFlat h hy (patches_open hy u r) (patches_cover hy u r) (extend hy u r) 0 ≅ M :=
  frameIso u.frames.line (restricted h hy u r) id (fun i => (trace_open h hy u r i).le)
    (trace_transition h hy u r)

theorem restrictionIso_one (i : u.frames.I) {T : Opens (Neighborhood.ideal A Y 0).base}
    (hi : T ≤ (restricted h hy u r).U i) :
    Descent.Frame.val (u.frames.line.frame i) (hi.trans (trace_open h hy u r i).le)
      ((restrictionIso h hy u r).hom.val.app (op T)
        (Descent.Frame.vec ((restricted h hy u r).atlas.basis i) hi 1)) = 1 :=
  frameIso_one u.frames.line (restricted h hy u r) id (fun j => (trace_open h hy u r j).le)
    (trace_transition h hy u r) i hi

end DivisorNeighborhoods.Lecture.Line.Unitary
