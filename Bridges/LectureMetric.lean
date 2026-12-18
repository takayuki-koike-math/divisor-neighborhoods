module

public import Bridges.SectionForm
public import ANNS.ChapterIII.FormPullback
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# From the fundamental form (95) to a positive real (1,1)-form

In ANNS the real metric is twice the real part of the Hermitian pairing.
This factor also appears in the unitarity condition for the wedge computation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent
open Kahler Coefficients Filter Complex Set
open scoped Topology ContDiff Manifold Matrix ComplexOrder ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {n : ℕ} {a : H n → OneOne.Mat n} {z : H n}

theorem fundamental_smooth (hs : NormalCoordinates.Smooth a z) :
    ContDiffAt ℝ ∞ (NormalCoordinates.form a) z := by
  unfold NormalCoordinates.form
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  exact fun j _ => ((contDiffAt_const (c := I)).mul (hs i j)).smul contDiffAt_const

theorem fundamental_real (ha : (a z).IsHermitian) :
    Real11 (NormalCoordinates.form a z) where
  real u v := by
    rw [NormalCoordinates.form_eval,OneOne.omega_real ha,Complex.ofReal_im]
  invariant u v := by
    simp [NormalCoordinates.form_value,OneOne.h_left,OneOne.h_right,← mul_assoc]

theorem fundamental_length (ha : (a z).IsHermitian) (v : H n) :
    thetaEntry (NormalCoordinates.form a z) v = OneOne.g (a z) v v := by
  rw [thetaEntry,NormalCoordinates.form_eval]
  have h := OneOne.g_J ha v v
  rw [J_realIn] at h
  have he := congrArg Complex.re h.symm
  rw [Complex.ofReal_re] at he
  exact he

theorem fundamental_positive (ha : (a z).PosDef) :
    Kahler.Positive (NormalCoordinates.form a z) where
  toReal11 := fundamental_real ha.isHermitian
  pos u hu := (fundamental_length ha.isHermitian u).symm ▸ OneOne.g_pos ha u hu

theorem fundamental_polar (a : H n → OneOne.Mat n) (z u v : H n) :
    Real11.polar (NormalCoordinates.form a z) u v = 2 * OneOne.h (a z) u v := by
  rw [Real11.polar,NormalCoordinates.recover a]
  ring

open ANNS.ManifoldExteriorDerivative
variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X]

theorem chartDifferential_eq (x : X) :
    chartDifferential (H n) x =
      (tangentSpaceCastModel 𝓘(ℝ,H n) x).toContinuousLinearMap := by
  let : IsManifold 𝓘(ℝ,H n) ∞ X := Gluing.real_manifold (H n) X
  rw [chartDifferential,mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source (H n) x)]
  apply ContinuousLinearMap.ext
  intro v
  exact tangentCoordChange_self (I := 𝓘(ℝ,H n)) (mem_extChartAt_source x)

end DivisorNeighborhoods.Lecture
