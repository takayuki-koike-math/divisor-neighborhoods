module

public import Bridges.LectureLevelMatrices

/-!
# Three signed integrations by parts in §4, in matrix notation

These statements include integrability of both sides. Before the
monotone convergence step the uncut total mass need not be finite.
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

open MeasureTheory Forms Transfer Coefficients

variable {n : ℕ} {X B : Type} [Ring B] [MeasurableSpace X] {D : Calculus B} {I : Integration D}
    {ν : Measure X} {u ψ : X → ℝ} {v : Volume I ν u} {s : ℝ} {χ : ℝ → ℝ}
    {q : Level v ψ χ s} {A U P G : X → Mat n}

/-- A signed integral equality including both finiteness assertions. -/
structure IntegralPair (ν : Measure X) (l r : X → ℝ) : Prop where
  left : Integrable l ν
  right : Integrable r ν
  eq : (∫ x, l x ∂ν) = ∫ x, r x ∂ν

/-- The curvature and the gradient of the auxiliary weight enter
separately. In particular, the first term on the right in the radial
identity is retained throughout the transition bands. -/
structure MatrixIntegrations (ν : Measure X) (u ψ : X → ℝ) (χ : ℝ → ℝ) (s : ℝ)
    (A U P G : X → Mat n) : Prop where
  first : IntegralPair ν
    (fun x => χ (s - ψ x) * mixedDensity (A x) (U x) (U x))
    (fun x => u x * (deriv (deriv χ) (s - ψ x) * mixedDensity (A x) (G x) (U x) -
      deriv χ (s - ψ x) * mixedDensity (A x) (P x) (U x)))
  radial : IntegralPair ν
    (fun x => Mass.kappa χ (ψ x - s) * mixedDensity (A x) (G x) (U x))
    (fun x => u x * (-(deriv (Mass.kappa χ) (ψ x - s) * mixedDensity (A x) (G x) (P x)) -
      Mass.kappa χ (ψ x - s) * mixedDensity (A x) (P x) (P x)))
  trace : IntegralPair ν
    (fun x => Mass.kappa χ (ψ x - s) * traceDensity (A x) (U x))
    (fun x => u x * (deriv (deriv (Mass.kappa χ)) (ψ x - s) * traceDensity (A x) (G x) +
      deriv (Mass.kappa χ) (ψ x - s) * traceDensity (A x) (P x)))

theorem transfer_pair (v : Volume I ν u) {a T R : B} (hs : I.compact (a * T))
    (hd : D.d T = 0) (hc : D.dc T = 0) (hr : D.ddc a = R) :
    IntegralPair ν (v.coeff (D.ddc v.V * (a * T))) (fun x => u x * v.coeff (R * T) x) :=
  ⟨v.integrable (I.mul_left _ hs), v.integrable_rhs hs hd hc hr, v.transfer hs hd hc hr⟩

theorem matrix_integrations (e : Evaluation q)
    (r : ∀ x, MatrixValues q x (A x) (U x) (P x) (G x)) :
    MatrixIntegrations ν u ψ χ s A U P G := by
  have cut (x : X) := (r x).cutoffs e
  constructor
  · have t : IntegralPair ν (fun x => χ (s - ψ x) * q.bulk x) (fun x => u x * q.first x) := by
      have he : v.coeff (D.ddc v.V * (q.H * (D.ddc v.V * q.W))) =
          (fun x => χ (s - ψ x) * q.bulk x) := by
        funext x
        rw [← mul_assoc, q.comm, mul_assoc, q.weight]
        rfl
      rw [← he]
      exact transfer_pair v q.supportH q.dclosed q.dcclosed q.first_id
    simp_rw [fun x => (r x).bulk, fun x => (cut x).1] at t
    exact t
  · have t : IntegralPair ν q.radial (fun x => u x * q.dradial x) :=
      transfer_pair v q.supportP q.dW q.dcW q.radial_id
    rw [funext fun x => (cut x).2.1] at t
    simp_rw [fun x => (cut x).2.2.2.1] at t
    exact t
  · have t : IntegralPair ν q.trace (fun x => u x * q.dtrace x) :=
      transfer_pair v q.supportK q.dZ q.dcZ q.trace_id
    rw [funext fun x => (cut x).2.2.1] at t
    simp_rw [fun x => (cut x).2.2.2.2] at t
    exact t

end DivisorNeighborhoods.Lecture
