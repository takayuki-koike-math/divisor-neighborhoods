module

public import Bridges.FlatAmbientV7
public import Bridges.FlatRankV7
public import Bridges.FlatOverlapV7
public import ANNS.ChapterIII.ReductionRegularSet

/-!
# The flat line on the open neighborhood as an ANNS bundle

Descend the very same circle-valued cocycle used to form the comparison
line. The ambient manifold is reduced, so ANNS III.2.123 applies to
the scalar transition values of the descended rank-one frames.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Line.Unitary
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Set TopologicalSpace CategoryTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 6000

variable {X : Type} [TopologicalSpace X] [T2Space X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} (h : A.Pure n) {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x : X, ∃ i, x ∈ V i) (b : Ueda.Flat.Cocycle V)

theorem matrixValue (i j : I)
    (p : ↥((ambientSystem h ho hc b).U i ⊓ (ambientSystem h ho hc b).U j)) :
    A.object.value p (((rankFrames (ambientSystem h ho hc b)).transition.matrix i j).val 0 0) =
      b.toComplex V i j p.val := by
  let d := ambientSystem h ho hc b
  have he := rankEntry d i j (T := d.U i ⊓ d.U j) inf_le_left inf_le_right
  refine Eq.trans ?_ (ambientValue h ho hc b i j inf_le_left inf_le_right p)
  rw [← he]
  exact congrArg (fun m : SpaceBundle.LinearGroup 1 => m.val 0 0)
    (SpaceBundle.eval_res (X := A.object) (le_refl _) p
      ((rankFrames d).transition.matrix i j)).symm

variable [SecondCountableTopology X]

def ambientFlat : SpaceBundle.Flat.Structure A.object (ambientSystem h ho hc b).sheaf 1 where
  positive := Nat.zero_lt_one
  frames := rankFrames (ambientSystem h ho hc b)
  compatible := by
    intro i j
    refine flatOverlap (example_2_31_i A.manifold) (Components.manifold_reduced A.manifold)
      _ ?_ ?_
    · have e : (fun p : ↥((ambientSystem h ho hc b).U i ⊓ (ambientSystem h ho hc b).U j) =>
          A.object.value p
            (((rankFrames (ambientSystem h ho hc b)).transition.matrix i j).val 0 0)) =
          (fun p : ↥(V i ∩ V j) => (b.val i j p : ℂ)) := by
        funext p
        exact (matrixValue h ho hc b i j p).trans
          (b.toComplex_on V i j p.val p.property.1 p.property.2)
      exact (congrArg IsLocallyConstant e).mpr
        ((b.val i j).isLocallyConstant.comp (fun z : Circle => (z : ℂ)))
    · intro p
      exact (congrArg norm (matrixValue h ho hc b i j p)).trans (b.toComplex_unit V i j p.val)

section Domain
variable (N : Opens X) (he : (⋃ i, V i) = (N : Set X))

omit [T2Space X] [SecondCountableTopology X] in
include ho in
theorem domainOpen (i : I) : IsOpen ((Subtype.val : N → X) ⁻¹' V i) :=
  (ho i).preimage continuous_subtypeVal

omit [T2Space X] [SecondCountableTopology X] in
include he in
theorem domainCover (x : N) : ∃ i, x ∈ (Subtype.val : N → X) ⁻¹' V i :=
  by
    obtain ⟨i,hx⟩ := mem_iUnion.mp (show x.val ∈ ⋃ i, V i by rw [he]; exact x.property)
    exact ⟨i,hx⟩

/-- Descent on N of the ambient patches, now viewed as opens of N itself. -/
abbrev onDomain :=
  (ambientSystem (Atlas.open_pure h N) (domainOpen ho N) (domainCover N he)
    (reduce (N : Set X) b)).sheaf

def flatOnDomain :
    SpaceBundle.Flat.Structure (A.openAtlas N).object (onDomain h ho b N he) 1 :=
  ambientFlat (Atlas.open_pure h N) (domainOpen ho N) (domainCover N he)
    (reduce (N : Set X) b)

/-- In the extended frames the transitions are exactly the functions used
for the comparison, on the whole overlap inside N. -/
theorem domainValue (i j : I)
    (p : ↥((flatOnDomain h ho b N he).frames.U i ⊓ (flatOnDomain h ho b N he).frames.U j)) :
    (A.openAtlas N).object.value p
      (((flatOnDomain h ho b N he).frames.transition.matrix i j).val 0 0) =
        b.toComplex V i j p.val.val := by
  refine (matrixValue (Atlas.open_pure h N) (domainOpen ho N) (domainCover N he)
    (reduce (N : Set X) b) i j p).trans ?_
  exact ((reduce (N : Set X) b).toComplex_on _ i j p.val p.property.1 p.property.2).trans
    (b.toComplex_on V i j p.val.val p.property.1 p.property.2).symm

end Domain
end DivisorNeighborhoods.Lecture.Line.Unitary
