module

public import Bridges.TraceSurfaceTopV7
public import Bridges.TraceSurfaceChernV7
public import Bridges.TraceSurfaceIntegralV7
public import Bridges.TraceSurfaceAdaptedV7

/-!
# Comparing the two curvature squares in a surface chart

The factor 2² in the ANNS integral is exactly the evaluation
on an oriented Lebesgue frame.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface
open ANNS.ChapterIII ComplexTangent ComplexGeometry MeasureTheory TopologicalSpace Set
open Exterior Kahler AnalyticGeometry DivisorMetric
open HolBundle HolBundle.Presentation Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR.Pairing HodgeVolume Bidegree.WithFrame
open scoped TensorProduct Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5400

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [SigmaCompactSpace X]
    {A : ComplexGeometry.Atlas X} {D : Weil.Divisor A.object}
    (a : A.Pure 2) (F : Lecture.WeilFrames A D) (g : (divisorBundle D).data.Metric)

local notation "L" => (divisorBundle D)

local notation "Box" => ANNS.BoxFormStokes.Model
variable [ChartedSpace (Box 3) X] [IsManifold 𝓘(ℝ,Box 3) ∞ X]
    {μ : Measure X} {I : Type} {c : I → OpenPartialHomeomorph X (Box 3)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}

theorem density_eq (x y : X) (hy : y ∈ (a.coord x).source) (hi : y ∈ F.base x)
    (T : Box 3 ≃L[ℝ] H 2) (ht : Lecture.LebesgueFrame T) :
    letI := a.charted
    ∀ {k : Kahler.Background (H 2) X}
      (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H 2))) (v : m.B),
    m.ev y v = put ((reference a F g).curvature F.cover y) →
    surfaceDensity L g a x ((divisorBundle D).data.localFrame (equation F x)) (a.coord x y) =
      m.coeff (v*v) y * (part 4 (divided (put (k.coeff x y)) 2)
        (T ∘ ANNS.BoxFormStokes.frame 3)).re := by
  let := a.charted
  let := a.complex ∞
  intro k m v he
  let d := divisorDisplay F x (a.admitted x)
  let z := a.coord x y
  let U := Bidegree.evaluate d.domain z (read (sameChart d) (ChernProduct.curvature g))
  have hu : U ∈ Lecture.paired 2 1 := by
    have h : U = Lecture.complexLevi (g.weight d ∘ (a.coord x).symm) z :=
      chern_weight L g d (d.to_domain ⟨hy,hi⟩)
    rw [h]
    exact Lecture.complexLevi_mem _ _
  have htype : Bidegree.ofType 2 2 (U ^ 2) := by
    rw [sq]
    exact Lecture.ofType_iff.mpr (Lecture.paired_mul hu hu)
  let α := DivisorNeighborhoods.Connection.ddc (g.weight d ∘ (a.coord x).symm) z
  have hc : Lecture.realize 2 U = put α := chern_value a L g x y hy ((divisorBundle D).data.localFrame (equation F x)) hi
  have hval : m.ev y v = put (α.compContinuousLinearMap (change (H 2) y x)) := by
    have hi' : y ∈ F.frames.W x := hi
    have h := ((reference a F g).frameWeight_smooth hi').levi_change hy
    rw [he,(reference a F g).curvature_frame F.cover hi',h]
    rfl
  change ((2:ℂ)^2 * Bidegree.density 2 (U ^ 2)).re = _
  rw [← ht.evaluate htype,map_pow,hc,sq,chart_square m x y hy α v hval,
    map_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Complex.mul_re,
    chart_volume_real k x y hy,mul_zero,sub_zero]
  rfl

end DivisorNeighborhoods.Trace.Surface
