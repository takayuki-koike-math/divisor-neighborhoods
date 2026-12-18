module

public import Bridges.TwistEquations
public import Bridges.LineClass

/-!
# The class of the analytic restriction of O(D)

Compare transition sections in the quotient rings on all overlaps.
Equality only on the reduced set would discard the higher infinitesimal data.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

open Descent Descent.Frame RankDescent
open OrderedCech OrderedCech.Comparison
set_option backward.defeqAttrib.useBackward true


namespace WeilFrames

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D) (h : A.Pure n) (J : DefiningIdeal A.object)

/-- The actual morphism of ringed spaces of the closed inclusion. -/
abbrev inclusion (J : DefiningIdeal A.object) : Line.Frames.space J ⟶ A.object.space.toRingedSpace :=
  J.inclusionMap.val.toShHom

/-- Pullback of the sheaf of allowed meromorphic functions in III.2.65. -/
abbrev inverseTwist (J : DefiningIdeal A.object) (D : Weil.Divisor A.object) :=
  (Modules.inverse (inclusion J)).obj (Cartier.Twist.sheaf (twist A D))

abbrev bundleFrames : Frames (Cartier.Twist.sheaf (twist A D)) 1 :=
  Cartier.Twist.coverFrames F.cover_eq (fun i => (F.localEq i).defines)

abbrev localLine : Line.Frames A X :=
  letI := h.charted
  Line.ofLine h (F.frames.bundle h)

theorem local_transition (i j : X) :
    (F.localLine h).g i j = ((F.localEq i).ratio (F.localEq j)).val := by
  apply Subtype.ext
  funext z
  exact Atlas.extend_eq ((F.localEq i).ratio (F.localEq j)).val z

abbrev restricted : Line.System (Line.Frames.space J) :=
  (F.localLine h).system J (fun x _ => ⟨x,F.mem x⟩)

theorem ambient_change (i j : X) {T : Opens X} (hi : T ≤ F.base i) (hj : T ≤ F.base j) :
    coeff (F.bundleFrames.line.frame i) (F.bundleFrames.line.frame j) hi hj =
      resR (le_inf hi hj) ((F.localLine h).g i j) := by
  rw [local_transition, ← (F.localEq i).change (F.localEq j)]
  let e := F.bundleFrames.line.frame i
  let f := F.bundleFrames.line.frame j
  have eq := Descent.Frame.trans_res e f (T := F.base i ⊓ F.base j)
    inf_le_left inf_le_right (le_inf hi hj)
  exact (congrArg (fun u => (unitSection A.object.space.toRingedSpace T u).toMul.val) eq).symm

/-- The two cocycles agree before passage to cohomology. -/
theorem pull_cochain :
    (FramePullback.frames (inclusion J) F.bundleFrames).line.a =
      (F.restricted h J).cochain := by
  funext t
  apply (unitSection (Line.Frames.space J) _).injective
  apply Additive.toMul.injective
  apply Units.ext
  let i : X := t 0
  let j : X := t 1
  let T := meet (X := A.object.space.toRingedSpace) F.base t
  have hi : T ≤ F.base i := fun _ hx => hx 0
  have hj : T ≤ F.base j := fun _ hx => hx 1
  refine (FramePullback.line (inclusion J) F.bundleFrames i j hi hj).trans ?_
  rw [F.ambient_change h, FramePullback.ringMap_res]
  rfl

theorem restricted_class :
    FramePullback.picMap (inclusion J) (Cartier.Twist.pic (twist A D)) =
      (F.restricted h J).pic := by
  apply (remark_3_104 (Line.Frames.space J)).injective
  rw [FramePullback.natural, Cartier.Twist.pic,
    remark_3_104_apply _ F.bundleFrames.line, FramePullback.pull_edges, Line.System.pic_cech]
  exact congrArg (leg (units (Line.Frames.space J)).obj 1 (F.restricted h J).cover)
    (cl_eq_mk _ _ _ _ (F.pull_cochain h J))

theorem restricted_iso :
    Nonempty (inverseTwist J D ≅ (F.restricted h J).sheaf) := by
  have e := F.restricted_class h J
  rw [Cartier.Twist.pic, FramePullback.picMap_apply, Line.System.pic] at e
  exact (class_eq_iff _ _).mp e

end WeilFrames
end DivisorNeighborhoods.Lecture
