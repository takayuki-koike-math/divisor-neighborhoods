module

public import ANNS.ChapterI.BoundaryDomainStokes

/-!
# Real coefficients of the Stokes primitive in Lemma 2.3

The Kähler calculus uses complex-valued forms, while the integrals in
Lemma 2.3 are real. Taking real parts on the ANNS section commutes with
the oriented face coefficient and its contribution to the derivative.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral ANNS.ManifoldExteriorDerivative
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

local notation "Box" => ANNS.BoxFormStokes.Model

namespace Faces

variable {r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Box r) X]

private def projectReal : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private def realForm (r : ℕ) : Form r →L[ℝ] Form r :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (Box r) ℂ ℂ (Fin r) projectReal

def realSection (η : Section (E := Box r) (M := X) r) : Section (E := Box r) (M := X) r :=
  fun x => (Complex.ofRealCLM.comp Complex.reCLM).compContinuousAlternatingMap (η x)

private theorem coordinate_real (e : OpenPartialHomeomorph X (Box r))
    (η : Section (E := Box r) (M := X) r) :
    coordinate e (realSection η) = realForm r ∘ coordinate e η := rfl

private theorem real_face (i : Fin (r+1)) (a : Form r) :
    faceCoefficient r i (realForm r a) = projectReal (faceCoefficient r i a) := by
  change ((-1 : ℤ)^i.val) • projectReal (a (i.removeNth (frame r))) =
    projectReal (((-1 : ℤ)^i.val) • a (i.removeNth (frame r)))
  rw [map_zsmul]

variable {A : Type} {d : A → OpenPartialHomeomorph X (Box r)}
    {η : Section (E := Box r) (M := X) r}

theorem smooth_real (e : OpenPartialHomeomorph X (Box r))
    (h : ContDiffOn ℝ ∞ (coordinate e η) e.target) :
    ContDiffOn ℝ ∞ (coordinate e (realSection η)) e.target := by
  rw [coordinate_real]
  exact (realForm r).contDiff.comp_contDiffOn h

theorem real_boundary (e : OpenPartialHomeomorph X (Box r))
    (η : Section (E := Box r) (M := X) r) (i : Fin (r+1)) (y : Box r) :
    (-faceCoefficient r i (coordinate e (realSection η) y)).re =
      (-faceCoefficient r i (coordinate e η y)).re := by
  rw [coordinate_real,Function.comp_apply,real_face,← map_neg]
  rfl

theorem real_derivative (j : A) (h : ContDiffOn ℝ ∞ (coordinate (d j) η) (d j).target)
    {y : Box r} (hy : y ∈ (d j).target) :
    derivativeCoefficients d (realSection η) j y = ((derivativeCoefficients d η j y).re : ℂ) := by
  change extDeriv (coordinate (d j) (realSection η)) y (frame r) =
    projectReal (extDeriv (coordinate (d j) η) y (frame r))
  rw [coordinate_real,extDeriv_coefficient,extDeriv_coefficient,
    fderiv_comp y (realForm r).differentiableAt
      ((h.contDiffAt ((d j).open_target.mem_nhds hy)).differentiableAt (by simp)),
    ContinuousLinearMap.fderiv,map_sum]
  exact Finset.sum_congr rfl fun i _ => real_face i _

end Faces
end DivisorNeighborhoods.Trace
