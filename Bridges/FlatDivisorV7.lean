module

public import Bridges.FlatRatioGeneratorV7

/-!
# The comparison section on the reduced support of the divisor

Use the quotient transitions on the common refinement from
`Line.comparison_formula`. The isomorphism with the restricted flat
line determines a specific generator of the comparison module.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace Line.Unitary
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {ι : Type} {D : Weil.Divisor A.object}
    (h : A.Pure n) (hd : Weil.Effective D) {V : ι → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : supportOf A D ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V)

/-- The ratio of the divisor and flat systems on the reduced support. -/
def comparisonRatio :=
  letI := h.charted
  let hy := supportAnalytic A D
  let E := WeilFrames.choose A hd
  let W := E.frames.W
  let L := E.frames.bundle h
  let p := divisorCommon h hd ho hc b
  let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
  let J := Neighborhood.ideal A (supportOf A D) 0
  let F := ofLine h L
  let G := ofLine h (flatLine h ho b)
  let B := ofLine h C
  Frames.ratio F G B J (F.covers_power hy (covers_support E) 0) (G.covers_power hy hc 0)
    (B.covers_power hy p.covers 0) Prod.snd Prod.fst (fun _ _ hi => hi.2)
    (fun _ _ hi => hi.1) (by
      intro i j x hi hj
      change (L.g i.2 j.2 x / ((leftMap V W).pull _ _ b).toComplex _ i j x) *
        b.toComplex V i.1 j.1 x = L.g i.2 j.2 x
      rw [refine_apply b W i j x hi hj, div_mul_cancel₀ _ (Flat.flat_ne b _ _ _)])

variable (e : onFlat h (supportAnalytic A D) ho hc b 0 ≅ onDivisor h hd 0)

/-- The section of the comparison module determined by the identification on Y. -/
def comparisonGenerator : H0 (comparisonModule h hd ho hc b 0) :=
  generator (comparisonRatio h hd ho hc b) e

theorem comparisonGenerator_generates : Generates (comparisonGenerator h hd ho hc b e) :=
  generator_generates (comparisonRatio h hd ho hc b) e

end Line.Unitary
end DivisorNeighborhoods.Lecture
