module

public import Bridges.EdgeNormal

/-!
# The tangential trace as a mixed top coefficient

The mixed determinant of the gradient and the Levi form detects the
tangential trace in a normal frame; it does so also when the Levi rank
is only one. The normalization here uses the undivided metric power.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {a d : Piece (H n) 2} {A : Mat n}


open Kahler.Boundary Coefficients
variable {b : H n ≃ₗ[ℂ] (Fin n → ℂ)} {g : H n →L[ℝ] ℝ}

/-- The mixed coefficient in the normal frame of the differential.
It is real, and all factorials are accounted for by the volume form. -/
theorem normal_coefficient (hn : 2 ≤ n) (ha : Real11 a) (N : NormalAxis b g) :
    let B := covariant (Kahler.omega b)
    ((n-2).factorial : ℂ) * traceProduct (B⁻¹ * covariant (radialForm g)) (B⁻¹ * covariant a) =
      ((N.factor * N.tangentTrace a : ℝ) : ℂ) := by
  intro B
  have h := omega_positive b
  have he := mixed_covariant hn (covariant_pos h) (radial_real g) ha
  rw [covariant_realize h.toReal11,volume_covariant] at he
  have he' := N.trace_identity (by simpa using hn) ha
  rw [Fintype.card_fin] at he'
  let c := ((n-2).factorial : ℂ) * traceProduct (B⁻¹ * covariant (radialForm g)) (B⁻¹ * covariant a)
  let d := ((N.factor * N.tangentTrace a : ℝ) : ℂ)
  have hz : (c - d) • vol b = 0 :=
    (sub_smul c d (vol b)).trans (sub_eq_zero.mpr (he.symm.trans he'))
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (volume_ne b))

theorem normal_mixed (hn : 2 ≤ n) (ha : Real11 a) (N : NormalAxis b g) :
    mixedDensity (covariant (Kahler.omega b)) (covariant (radialForm g)) (covariant a) =
      N.factor * N.tangentTrace a :=
  congrArg Complex.re (normal_coefficient hn ha N)

theorem unitary_covariant (hA : A.PosDef) :
    ∃ b : H n ≃ₗ[ℂ] (Fin n → ℂ), covariant (Kahler.omega b) = A := by
  have hp := fundamental_positive (a := fun _ : H n => A) (z := 0) hA
  let b := LinearEquiv.refl ℂ (H n)
  exact ⟨hp.unitary b,by rw [hp.unitary_spec,covariant_form]⟩

/-- No diagonalization of the two mixed inputs in a common frame is needed. -/
theorem mixed_tangent_iff (hn : 2 ≤ n) (hA : A.PosDef) (ha : Real11 a)
    (hp : ∀ v, 0 ≤ thetaEntry a v) :
    mixedDensity A (covariant (radialForm g)) (covariant a) = 0 ↔
      g ≠ 0 → ∀ v, ComplexTangent g v → ∀ w, a ![v,w] = 0 := by
  obtain ⟨b,rfl⟩ := unitary_covariant hA
  constructor
  · intro hz hg
    obtain ⟨N⟩ := NormalAxis.exists_axis b (by simpa using hn) hg
    rw [normal_mixed hn ha N] at hz
    exact N.trace_null ha hp ((mul_eq_zero.mp hz).resolve_left N.factor_pos.ne')
  intro he
  by_cases hg : g = 0
  · subst g
    have hx : gradientVector (0 : H n →L[ℝ] ℝ) = 0 := by funext x; simp [gradientVector]
    rw [radial_matrix,hx]
    simp [mixedDensity,traceProduct]
  obtain ⟨N⟩ := NormalAxis.exists_axis b (by simpa using hn) hg
  rw [normal_mixed hn ha N,NormalAxis.tangentTrace]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j hj
  rw [thetaEntry,he hg _ (N.tangent_axis (Finset.mem_erase.mp hj).1),Complex.zero_re]

end DivisorNeighborhoods.Lecture
