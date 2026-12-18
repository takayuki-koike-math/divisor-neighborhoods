module

public import Bridges.Quadratic
public import Bridges.KahlerVolume

/-!
# Normalization check in all dimensions n ≥ 2

With any linear complex coordinates b, the standard form in those
coordinates and π times the squared norm give the coefficient n!
relative to ωⁿ/n!. The last theorem specializes to the complex plane
of dimension two.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients ANNS Complex Matrix
open ANNS.HermitianSignature ANNS.ManifoldExteriorDerivative
open scoped Topology ContDiff Manifold TangentNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem Form.coefficient_self (Ω : Form E M) (hn : 2 ≤ Module.finrank ℂ E)
    {u : M → ℝ} {x : M} (h : SmoothAt E u x) (he : leviForm E u x = Ω.sectionForm x) :
    Ω.squareCoefficient u x = (Module.finrank ℂ E).factorial := by
  have hh := Ω.square_eq hn h
  rw [he,← pow_succ',← pow_succ',show Module.finrank ℂ E - 2 + 1 + 1 = Module.finrank ℂ E
    by omega] at hh
  have hw : ((Module.finrank ℂ E).factorial : ℂ) • Ω.volumeAt x =
      put (Ω.sectionForm x) ^ Module.finrank ℂ E :=
    scaled_divided (put (Ω.sectionForm x)) (Module.finrank ℂ E)
  have hz := sub_eq_zero.mpr (hw.trans hh)
  have hs := (sub_smul ((Module.finrank ℂ E).factorial : ℂ)
    (Ω.squareCoefficient u x : ℂ) (Ω.volumeAt x)).trans hz
  have hval := sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right (Ω.volumeAt_ne_zero x))
  exact_mod_cast hval.symm

namespace Constant

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem standard (b : E ≃ₗ[ℂ] (ι → ℂ)) (hn : 2 ≤ Module.finrank ℂ E) :
    ∃ (Ω : Form E E) (u : E → ℝ),
      Ω.sectionForm = sectionForm (omega b) ∧
      (∀ x, u x = Real.pi * (∑ i, ‖b x i‖ ^ 2)) ∧
      SmoothPsh E u Set.univ ∧
      ∀ x, leviForm E u x = Ω.sectionForm x ∧
        Ω.squareCoefficient u x = (Module.finrank ℂ E).factorial := by
  let a := omega b
  have ha := omega_positive b
  obtain ⟨Ω,hΩ⟩ := (closed a ha).realize
  have he (z : E) : leviForm E (potential a) z = Ω.sectionForm z := by
    rw [leviForm,ddc _ ha.toReal11,hΩ]
    change a.compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) z) = _
    rw [mfderiv_id]
    rfl
  refine ⟨Ω,potential a,hΩ,?_,?_,fun x => ⟨he x,Ω.coefficient_self hn
    (show SmoothAt E (potential a) x from (smooth a).contDiffAt) (he x)⟩⟩
  · intro x
    rw [potential,B_apply,show a = form b 1 from rfl,form_line b isHermitian_one,ofReal_re,
      matrixForm,one_mulVec,dotProduct,Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]
  · refine ⟨(smooth a).contMDiff.contMDiffOn,?_⟩
    intro x _ v
    rw [ddc _ ha.toReal11]
    by_cases hv : v = 0
    · rw [thetaEntry,omega,form_line b isHermitian_one,hv]
      simp [matrixForm]
    · exact (ha.pos _ hv).le

theorem dimension_two :
    ∃ (Ω : Form (Fin 2 → ℂ) (Fin 2 → ℂ)) (u : (Fin 2 → ℂ) → ℝ),
      (∀ x, u x = Real.pi * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) ∧
      SmoothPsh (Fin 2 → ℂ) u Set.univ ∧
      ∀ x, leviForm (Fin 2 → ℂ) u x = Ω.sectionForm x ∧ Ω.squareCoefficient u x = 2 := by
  obtain ⟨Ω,u,_,hu,hp,he⟩ := standard (LinearEquiv.refl ℂ (Fin 2 → ℂ)) (by simp)
  exact ⟨Ω,u,by simpa [Fin.sum_univ_two] using hu,hp,by simpa [Nat.factorial] using he⟩

end Constant
end DivisorNeighborhoods.Kahler
