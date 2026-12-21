module

public import ANNSUedaBridge.UedaComparisonGlobal
public import Bridges.FlatExtensionV7

/-!
# The flat class on the compact support

Record the class of the actual unitary frames, both on the support and on
the open neighborhood. ANNS III.2.130 applies on the compact support.
No uniqueness of the flat structure on the entire open set is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven.CompactFlat
open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIV.JetTopology
open scoped Classical
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5500

variable {R T : LocRingSpC} {M : Modules.Mod R.space.toRingedSpace}

/-- Use the cocycle on the cover of the given frames. -/
def framePhase (u : SpaceBundle.Flat.Structure R M 1) : ComparisonLine.Phase R.space.toTopCat :=
  leg (loc R).obj 1 u.frames.cover
    (cl (FlatLines.lift_frames u).choose (FlatLines.lift_frames u).choose_spec.1)

theorem framePhase_pic (u : SpaceBundle.Flat.Structure R M 1) (hM : Modules.Invertible M) :
    FlatLines.I R (framePhase u) = Descent.lineClass M hM := by
  apply (Descent.remark_3_104 _).injective
  rw [framePhase,I_cech,globalCoeff_leg,cl_cm,Descent.remark_3_104_apply hM u.frames.line]
  exact congrArg (leg (hol R).obj 1 u.frames.cover)
    (cl_eq_mk _ _ _ _ (FlatLines.lift_frames u).choose_spec.2)

open ComparisonLine

variable {f : T ⟶ R} {L : Inv T}

/-- Represent the extension by the chosen unitary frames of the extended line. -/
private def frameLift (a : ExtensionLine f (ComparisonLine.cl L))
    (v : SpaceBundle.Flat.Structure (R.restrict a.V) a.L.val 1) :
    ComparisonLine.Lift f (ComparisonLine.cl L) where
  V := a.V
  contains := a.contains
  flat := framePhase v
  same := by
    rw [framePhase_pic v a.L.property]
    exact (pull_cl (core f a.contains) a.L).trans a.same

open Lecture
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {Y : Set X}
    (hy : AnalyticSubset A.object Y) (hk : IsCompact Y)

/-- Restrict the circle class to the actual reduced analytic support. -/
def onSupport {V : Opens A.object.space}
    (h : ComparisonLine.base (Neighborhood.ideal A Y 0).inclusionMap ⊆ (V : Set A.object.space))
    (b : Ph V) : ComparisonLine.Phase (Neighborhood.ideal A Y 0).object.space.toTopCat := by
  let := ambient_regular (example_2_31_i A.manifold)
  have k : IsCompact (Neighborhood.ideal A Y 0).support := by
    rw [Neighborhood.support hy 0]
    exact hk
  let : CompactSpace (Neighborhood.ideal A Y 0).object.space := isCompact_iff_compactSpace.mp k
  exact fromCenter (Neighborhood.ideal A Y 0).inclusionMap
    (identify (Neighborhood.ideal A Y 0).inclusion_closed.injective)
    (ComparisonLine.restrict (X:=A.object.space.toTopCat) h b)

variable {D : ComparisonLine.Inv (Neighborhood.ideal A Y 0).object}
    (a : ExtensionLine (Neighborhood.ideal A Y 0).inclusionMap (ComparisonLine.cl D))
    (v : SpaceBundle.Flat.Structure (A.object.restrict a.V) a.L.val 1)
    (u : SpaceBundle.Flat.Structure (Neighborhood.ideal A Y 0).object D.val 1)

private theorem phase_restricts
    (b : ComparisonLine.Lift (Neighborhood.ideal A Y 0).inclusionMap (ComparisonLine.cl D)) :
    onSupport hy hk b.contains b.flat = framePhase u := by
  let := ambient_regular (example_2_31_i A.manifold)
  have k : IsCompact (Neighborhood.ideal A Y 0).support := by
    rw [Neighborhood.support hy 0]
    exact hk
  let : CompactSpace (Neighborhood.ideal A Y 0).object.space := isCompact_iff_compactSpace.mp k
  apply FlatLines.lemma_2_130 (Line.Unitary.center_space hy)
  exact (b.restricts (Neighborhood.ideal A Y 0).inclusion_closed.injective).trans
    (framePhase_pic u D.property).symm

/-- The ANNS lift restricts to the phase class of the prescribed frames. -/
theorem liftRestriction :
    onSupport hy hk a.contains a.asLift.flat = framePhase u :=
  phase_restricts hy hk u a.asLift

/-- The actual frames used for the extension give the prescribed class on the support. -/
theorem frameRestriction :
    onSupport hy hk a.contains (framePhase v) = framePhase u :=
  phase_restricts hy hk u (frameLift a v)

end DivisorNeighborhoods.VersionSeven.CompactFlat
