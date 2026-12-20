module

public import Bridges.LectureHessian
public import ANNS.ChapterIII.ChernCommonForms

/-!
# The normalized Chern form in a local frame on a surface

Read the common Chern form of ANNS III.2.146 in the chart of a local
frame. Formula (149) and the alternating realization of the complex
Hessian identify it with the normalized curvature used in v7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Bidegree HolBundle HolBundle.Presentation
open Dolbeault.ScalarForms.Smooth.Flatness CurrentDR.Pairing
open Exterior Filter TopologicalSpace
open scoped Topology ContDiff TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 5800

variable {X : TopCat.{0}} {A : ComplexGeometry.Atlas X}

/-- The scalar field on the chart of the chosen frame is the normalized
complex Hessian of the real metric weight. -/
theorem chern_weight (L : HolBundle.Object A 1) (g : L.data.Metric)
    (d : L.data.Display) {z : H d.dim} (hz : z ∈ d.domain) :
    evaluate d.domain z (read (sameChart d) (ChernProduct.curvature g)) =
      Lecture.complexLevi (g.weight d ∘ d.e.symm) z := by
  have he : (g.φ d).val =ᶠ[𝓝 z] Hypersurface.lift (g.weight d ∘ d.e.symm) := by
    filter_upwards [d.domain.isOpen.eventually_mem hz] with y hy
    exact g.phi_apply d ⟨y,hy⟩
  have hh : Levi.hessian (g.φ d).val z =
      Levi.hessian (Hypersurface.lift (g.weight d ∘ d.e.symm)) z := by
    ext i j
    exact Levi.levi_congr he (OneOne.e i) (OneOne.e j)
  rw [ChernProduct.curvature,ChernProduct.common_read]
  change evaluate d.domain z ((Complex.I / (2 * (Real.pi : ℂ))) • g.lineTheta d) = _
  rw [g.formula_149,Metric.localWeight,WithFrame.Connection.scalar_eq,
    ddc_evaluate _ hz,hh,Lecture.complexLevi]

/-- Evaluate the same form in the coordinates based at x, in any
holomorphic frame defined at y. -/
theorem chern_value (a : A.Pure 2) (L : HolBundle.Object A 1) (g : L.data.Metric)
    (x y : X) (hy : y ∈ (a.coord x).source) {U : Opens X} (F : L.data.Frame U) (hx : y ∈ U) :
    let d := L.data.display ⟨2,a.coord x⟩ (a.admitted x) F
    Lecture.realize 2 (evaluate d.domain (a.coord x y)
      (read (sameChart d) (ChernProduct.curvature g))) =
      put (Connection.ddc (g.weight d ∘ (a.coord x).symm) (a.coord x y)) := by
  intro d
  have hz : d.e y ∈ d.domain := d.to_domain ⟨hy,hx⟩
  have hf := (g.smooth_weight d).contDiffAt (d.domain.isOpen.mem_nhds hz)
  exact (congrArg (Lecture.realize d.dim) (chern_weight L g d hz)).trans
    (Lecture.realize_ddc (hf.of_le (by simp)))

end DivisorNeighborhoods.Trace
