module

public import Bridges.LineClass

/-!
# The reduced support in the flat extension of v7

The ideal defining Y₀ is I_Y itself. Hence on Y₀ equality of the
values of two transition functions gives equality of their sections,
including at singular points. This step only uses order zero.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Line.Unitary
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} {Y : Set X}

theorem center_ideal (A : ComplexGeometry.Atlas X) (Y : Set X) :
    Neighborhood.ideal A Y 0 = vanishing A.object Y := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [Neighborhood.ideal,WeilOrder.power_stalk,Nat.zero_add,pow_one]

theorem center_value (V : Opens X) (f : A.Ring V) (x : (Neighborhood.ideal A Y 0).pre V) :
    (Neighborhood.ideal A Y 0).object.value (U := (Neighborhood.ideal A Y 0).pre V) x
      ((Neighborhood.ideal A Y 0).restriction V f) = f.val ⟨x.val.val,x.property⟩ :=
  ((Neighborhood.ideal A Y 0).value_restrict (R := A.object) (U := V) x f).trans
    (Atlas.value (A := A) (W := V) f ⟨x.val.val,x.property⟩)

variable [T2Space X] [SecondCountableTopology X]

theorem center_space (hy : AnalyticSubset A.object Y) :
    IsComplexSpace (Neighborhood.ideal A Y 0).object := by
  rw [center_ideal]
  exact (Reduction.canonical (example_2_31_i A.manifold) hy).2.1

theorem center_reduced (hy : AnalyticSubset A.object Y) :
    Reduced (Neighborhood.ideal A Y 0).object := by
  rw [center_ideal]
  exact (Reduction.canonical (example_2_31_i A.manifold) hy).2.2.1

theorem center_ext (hy : AnalyticSubset A.object Y)
    {T : Opens (Neighborhood.ideal A Y 0).base} {f g : (Neighborhood.ideal A Y 0).ring T}
    (e : ∀ x : T, (Neighborhood.ideal A Y 0).object.value (U := T) x f =
      (Neighborhood.ideal A Y 0).object.value (U := T) x g) : f = g :=
  ReducedFunctions.ext (R := (Neighborhood.ideal A Y 0).object) (U := T) (s := f) (t := g)
    (center_space hy) (center_reduced hy) e

end DivisorNeighborhoods.Lecture.Line.Unitary
