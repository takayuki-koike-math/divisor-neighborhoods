module

public import ANNS.ChapterIII.SurfaceGeometricPair

/-!
# The surface case in the introduction of v7

In complex dimension two the divided power of the Kähler form is one.
The integer on the other side is the intersection pairing of ANNS
III.2.144, defined by degrees on the normalized prime components.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry Integration Integration.Source
open DivisorCurrent DivisorMetric HolBundle CurveMass Intersection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5600

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (a : A.Pure 2) (D : Cycle A.object)

/-- The integer D.D, with both copies of D carrying their multiplicities. -/
def selfIntersection : ℤ :=
  divisorPair A.manifold (A.pure_iff.mpr a) D D.val

theorem selfIntersection_components :
    selfIntersection a D = ∑ P ∈ CurveIndex.active D.val D.compact, D.val.val P *
      componentDegree A.manifold (A.pure_iff.mpr a)
        (resolver A.manifold (A.pure_iff.mpr a)) P (CurveIndex.lineOf A.manifold D.val) :=
  definition_2_144 A.manifold (A.pure_iff.mpr a) _ D D.val

variable (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X)
    (g : (divisorBundle D.val).data.Metric)

/-- The current formula of v7 on a surface. Cutting off only serves to
make the smooth curvature a test form on a possibly noncompact X. -/
def currentDegree (χ : Cutoff A.manifold (chartDim a) (Weil.support D.val)) : ℝ :=
  ((Intersection.current_exists a C K D).exists.choose
    (Cut A.manifold (chartDim a) C K χ (curvatureForm a C (divisorBundle D.val) g))).re

theorem currentDegree_eq (χ : Cutoff A.manifold (chartDim a) (Weil.support D.val)) :
    currentDegree a D C K g χ = (selfIntersection a D : ℝ) := by
  have h : _ = (bundlePair a D (Line.cl (divisorBundle D.val)) : ℂ) :=
    signed_cut a C K D (resolver A.manifold (A.pure_iff.mpr a)) (divisorBundle D.val) g
      (Intersection.current_exists a C K D).exists.choose_spec χ
  unfold currentDegree selfIntersection
  rw [h,bundlePair_divisor]
  simp

/-- A single cutoff works for every metric, including for singular support. -/
theorem currentDegree_realized :
    ∃ χ : Cutoff A.manifold (chartDim a) (Weil.support D.val),
      ∀ h : (divisorBundle D.val).data.Metric, currentDegree a D C K h χ =
        (selfIntersection a D : ℝ) :=
  ⟨(exists_cutoff A.manifold (chartDim a) D.compact).some,
    fun h => currentDegree_eq a D C K h _⟩

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (G : Fundamental.Metric a)

/-- The compactly supported smooth pairing in (2.9) has the same value. -/
theorem chern_square (hg : CompactSupport.Adapted D.val g) :
    (ChernProduct.intersection G g g).re = (selfIntersection a D : ℝ) := by
  rw [divisorPair_integral D G hg D.val g,selfIntersection]
  simp

end DivisorNeighborhoods.Trace.Surface
