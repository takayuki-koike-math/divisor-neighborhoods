module

public import Bridges.Compact.CompactPatches
public import Bridges.Compact.CompactPull
public import ANNSUedaBridge.UedaComparisonGlobal

/-!
# The flat line on the reduced support

Use the extension on an open neighborhood supplied by ANNS IV.6.
The ambient circle transitions and the pullback of the flat frames
give the same sections on the reduced center, even at singular points.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open Lecture.Line.Unitary Opposite
open ANNS.ChapterIV.JetTopology.ComparisonLine
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 6400

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

namespace CompactFlat

abbrev J (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) :=
  Neighborhood.ideal A (supportOf A D) 0

abbrev divisor : Inv (J A D).object :=
  ⟨Line.onDivisor h hd 0,Line.divisor_invertible h hd 0⟩

abbrev Extension := ExtensionLine (J A D).inclusionMap (cl (divisor h hd))

/-- Obtain the extension from the flat structure before making
any choices involving the potential or the order of a thickening. -/
def data (u : DivisorFlat h hd) (hY : IsCompact (supportOf A D)) : Extension h hd :=
  Classical.choice (closed_extension (example_2_31_i A.manifold) (J A D)
    ((Neighborhood.support (supportAnalytic A D) 0).symm ▸ hY) (divisor h hd) ⟨u⟩)

variable (a : Extension h hd)

abbrev frames := Classical.choice a.unitary

abbrev inclusion := core (J A D).inclusionMap a.contains

theorem inclusion_apply (x : (J A D).base) :
    ((inclusion h hd a).val.base x).val = x.val :=
  core_apply (J A D).inclusionMap a.contains x

theorem inside : supportOf A D ⊆ a.V.carrier := by
  intro x hx
  have hy : x ∈ (J A D).support := (Neighborhood.support (supportAnalytic A D) 0).symm.le hx
  exact a.contains ⟨⟨x,hy⟩,rfl⟩

theorem covers : supportOf A D ⊆ ⋃ i, patches (frames h hd a) i := by
  rw [neighborhood]
  exact inside h hd a

abbrev traceSystem :=
  systemOfFlat h (supportAnalytic A D) (opened (frames h hd a))
    (covers h hd a) (transitions (frames h hd a))

abbrev traceFrames := pulledFrame (inclusion h hd a) (frames h hd a)

theorem trace_open (i : (frames h hd a).frames.I) :
    (traceSystem h hd a).U i = (traceFrames h hd a).family i := by
  apply SetLike.ext
  intro x
  change x.val ∈ patches (frames h hd a) i ↔
    (inclusion h hd a).val.base x ∈ (frames h hd a).frames.U i
  rw [← patch_iff, inclusion_apply]


/-- Equality as sections on every common open of the reduced support. -/
theorem trace_eq (i j : (frames h hd a).frames.I)
    {T : TopologicalSpace.Opens (J A D).base}
    (hi : T ≤ (traceSystem h hd a).U i) (hj : T ≤ (traceSystem h hd a).U j) :
    (traceSystem h hd a).atlas.g i j hi hj =
      (traceFrames h hd a).atlas.g i j (hi.trans (trace_open h hd a i).le)
        (hj.trans (trace_open h hd a j).le) := by
  apply center_ext (A := A) (Y := supportOf A D) (supportAnalytic A D) (T := T)
  intro p
  let v := frames h hd a
  let y := (inclusion h hd a).val.base p.val
  have he : y.val = p.val.val := inclusion_apply h hd a _
  refine (transition_value h (supportAnalytic A D) (opened v) (covers h hd a)
    (transitions v) i j hi hj p).trans ?_
  refine Eq.trans ?_ (pulled_value (inclusion h hd a) v i j
    (hi.trans (trace_open h hd a i).le) (hj.trans (trace_open h hd a j).le) p).symm
  rw [← he]
  exact transition_apply v i j y (by rw [he]; exact hi p.property) (by rw [he]; exact hj p.property)

def traceIso :
    Line.onFlat h (supportAnalytic A D) (opened (frames h hd a)) (covers h hd a)
      (transitions (frames h hd a)) 0 ≅ (back (inclusion h hd a) a.L).val :=
  frameIso (traceFrames h hd a) (traceSystem h hd a) id
    (fun i => (trace_open h hd a i).le) (trace_eq h hd a)

theorem traceIso_one (i : (frames h hd a).frames.I) {T : TopologicalSpace.Opens (J A D).base}
    (hi : T ≤ (traceSystem h hd a).U i) :
    Descent.Frame.val ((traceFrames h hd a).frame i) (hi.trans (trace_open h hd a i).le)
      ((traceIso h hd a).hom.val.app (op T)
        (Descent.Frame.vec ((traceSystem h hd a).atlas.basis i) hi 1)) = 1 :=
  frameIso_one (traceFrames h hd a) (traceSystem h hd a) id
    (fun j => (trace_open h hd a j).le) (trace_eq h hd a) i hi

/-- The holomorphic identification used to choose the initial generator. -/
def identify : Line.onFlat h (supportAnalytic A D) (opened (frames h hd a)) (covers h hd a)
      (transitions (frames h hd a)) 0 ≅ Line.onDivisor h hd 0 :=
  traceIso h hd a ≪≫ Classical.choice
    ((Descent.class_eq_iff (back (inclusion h hd a) a.L).property (divisor h hd).property).mp a.same)

end CompactFlat
end DivisorNeighborhoods.VersionSeven
