module

public import Bridges.LecturePairings

/-!
# The seven coefficients on the cutoff band and the bulk coefficient

Here A, U, P and G are respectively the matrices of ω, ddᶜu, ddᶜψ and
dψ ∧ dᶜψ in the point chart. No eigenbasis or prescribed coefficient
enters the matrix calculation. The last theorem records the signs of
both derivatives of the inner and outer cutoffs.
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

open Forms Transfer Coefficients MeasureTheory

variable {n : ℕ} {X B : Type} [Ring B] [MeasurableSpace X] {D : Calculus B} {I : Integration D}
    {ν : Measure X} {u ψ : X → ℝ} {v : Volume I ν u} {x : X} {s : ℝ} {χ : ℝ → ℝ}
    {q : Level v ψ χ s} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    {a d : Piece (H n) 2} {g : H n →L[ℝ] ℝ}
    {A U P G : Mat n}

/-- All eight identities refer to the *same* level and metric. -/
structure MatrixValues (q : Level v ψ χ s) (x : X) (A U P G : Mat n) : Prop where
  bulk : q.bulk x = mixedDensity A U U
  radial : Coefficients.radial q x = mixedDensity A G U
  trace : Coefficients.trace q x = traceDensity A U
  mixed : Coefficients.mixed q x = mixedDensity A P U
  gradientCurvature : Coefficients.gradientCurvature q x = mixedDensity A G P
  curvatureSquare : Coefficients.curvatureSquare q x = mixedDensity A P P
  gradientTrace : Coefficients.gradientTrace q x = traceDensity A G
  curvatureTrace : Coefficients.curvatureTrace q x = traceDensity A P

theorem matrix_values (r : Reading v x b) (hn : 2 ≤ n)
    (hu : r.ev (D.ddc v.V) = put a) (ha : Real11 a)
    (hp : r.ev (D.ddc q.P) = put d) (hd : Real11 d)
    (hg : r.ev (gradient q) = put (Kahler.radialForm g))
    (hw : r.ev q.W = put (Kahler.omega b) ^ (n-2))
    (hz : r.ev q.Z = put (Kahler.omega b) ^ (n-1)) :
    MatrixValues q x (covariant (Kahler.omega b)) (covariant a) (covariant d)
      (covariant (Kahler.radialForm g)) := by
  have hn' : 1 ≤ n := by omega
  exact ⟨read_mixed r hn hu ha hu ha hw,
    read_mixed r hn hg (radial_real g) hu ha hw,
    read_trace r hn' hu ha hz, read_mixed r hn hp hd hu ha hw,
    read_mixed r hn hg (radial_real g) hp hd hw,
    read_mixed r hn hp hd hp hd hw, read_trace r hn' hg (radial_real g) hz,
    read_trace r hn' hp hd hz⟩

/-- In the original signs of the two chain rules in §4. The inner argument
is s − ψ and the outer one is ψ − s. -/
theorem MatrixValues.cutoffs (e : Evaluation q) (r : MatrixValues q x A U P G) :
    q.first x = deriv (deriv χ) (s - ψ x) * mixedDensity A G U -
      deriv χ (s - ψ x) * mixedDensity A P U ∧
    q.radial x = Mass.kappa χ (ψ x - s) * mixedDensity A G U ∧
    q.trace x = Mass.kappa χ (ψ x - s) * traceDensity A U ∧
    q.dradial x = -(deriv (Mass.kappa χ) (ψ x - s) * mixedDensity A G P) -
      Mass.kappa χ (ψ x - s) * mixedDensity A P P ∧
    q.dtrace x = deriv (deriv (Mass.kappa χ)) (ψ x - s) * traceDensity A G +
      deriv (Mass.kappa χ) (ψ x - s) * traceDensity A P := by
  rw [e.first_eq, e.radial_eq, e.trace_eq, e.dradial_eq, e.dtrace_eq, r.radial, r.mixed,
    r.trace, r.gradientCurvature, r.curvatureSquare, r.gradientTrace, r.curvatureTrace]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end DivisorNeighborhoods.Lecture
