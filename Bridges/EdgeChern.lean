module

public import ANNS.ChapterIII.LineCurvatureForms
public import ANNS.ChapterIII.LineHessian
public import Bridges.EdgeAcross
public import Bridges.TwistEquations
public import Bridges.LectureHessian

/-!
# The ANNS line-bundle curvature

Compare formula (149) of ANNS III.2.21 with the normalized real exterior
derivative in v7. The source of the curvature is the ANNS Chern connection.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

open Bundle
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H 1) V)]
  {L : HolBundle.Presentation A V 1} (m : L.Metric) (a : L.Display)

/-- Evaluating the global ANNS normalized Chern form in a frame. -/
theorem chern_evaluate {z : H a.dim} (hz : z ∈ a.domain)
    {f : H a.dim → ℝ} (he : ∀ᶠ w in 𝓝 z, m.weight a (a.e.symm w) = f w) :
    evaluate a.domain z ((m.chernReal ⊤).val ⟨a,le_top⟩) = complexLevi f z := by
  have hv : (m.chernReal ⊤).val ⟨a,le_top⟩ =
      (2 * (Real.pi : ℂ))⁻¹ • (Complex.I • m.lineTheta a) := by
    rw [m.chernReal_apply, smul_smul, div_eq_inv_mul]
    rfl
  rw [hv,map_smul,m.curvature_of_weight a hz f he]
  rfl

/-- Evaluation in the ANNS exterior algebra followed by the real tangent
space realization gives exactly the normalization used in Lemma 4.1. -/
theorem chern_realize {z : H a.dim} (hz : z ∈ a.domain) :
    realize a.dim (evaluate a.domain z ((m.chernReal ⊤).val ⟨a,le_top⟩)) =
      Exterior.put (Connection.ddc (m.weight a ∘ a.e.symm) z) := by
  rw [chern_evaluate m a hz (f := m.weight a ∘ a.e.symm) (.of_forall fun _ => rfl)]
  exact realize_ddc (((m.smooth_weight a).contDiffAt
    (a.domain.isOpen.mem_nhds hz)).of_le (by simp))

/-- The d dᶜ description is compatible with evaluation on every display. -/
theorem chern_ddc {z : H a.dim} (hz : z ∈ a.domain) :
    realize a.dim (evaluate a.domain z (d (direction a.domain)
      (dc (direction a.domain) (m.localWeight a)))) =
      Exterior.put (Connection.ddc (m.weight a ∘ a.e.symm) z) := by
  rw [← m.formula_149]
  exact chern_realize m a hz

end DivisorNeighborhoods.Lecture
