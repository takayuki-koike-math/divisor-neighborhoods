module

public import Bridges.BandLocal
public import Bridges.LectureFirstTransfer
public import DivisorNeighborhoods.Endpoint

/-!
# The three transfers and their estimates in the same coordinates

A level supplies the signed integrals and the pointwise bounds of
Section 4. Its densities agree with the matrix expressions including
the signs of both derivatives of the cutoffs.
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

open Forms Transfer Coefficients MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal


variable {n : ℕ} {X : Type} [MeasurableSpace X] {ν : Measure X}
    {u ψ : X → ℝ} {χ : ℝ → ℝ} {s C μ : ℝ} {A U P G : X → Mat n}

def mixedMass (ν : Measure X) (ψ : X → ℝ) (χ : ℝ → ℝ) (A U : X → Mat n) :=
  Mass.truncated ν (fun x => ENNReal.ofReal (mixedDensity (A x) (U x) (U x))) ψ χ

def radialDensity (ψ : X → ℝ) (χ : ℝ → ℝ) (A U G : X → Mat n) (s : ℝ) (x : X) : ℝ :=
  Mass.kappa χ (ψ x - s) * mixedDensity (A x) (G x) (U x)

def traceOnBand (ψ : X → ℝ) (χ : ℝ → ℝ) (A U : X → Mat n) (s : ℝ) (x : X) : ℝ :=
  Mass.kappa χ (ψ x - s) * traceDensity (A x) (U x)

/-- The level data identify all five signed integrands. -/
def BandExpressions (ν : Measure X) (u ψ : X → ℝ) (χ : ℝ → ℝ) (s C μ : ℝ)
    (A U P G : X → Mat n) : Prop :=
  ∃ d : Mass.BandData ν u ψ (mixedMass ν ψ χ A U s) C μ s,
    ∀ x, u x * d.first x = firstTerm u ψ χ s A U P G x ∧
      d.radial x = radialDensity ψ χ A U G s x ∧
      d.trace x = traceOnBand ψ χ A U s x ∧
      d.dradial x = -(deriv (Mass.kappa χ) (ψ x - s) * mixedDensity (A x) (G x) (P x)) -
        Mass.kappa χ (ψ x - s) * mixedDensity (A x) (P x) (P x) ∧
      d.dtrace x = deriv (deriv (Mass.kappa χ)) (ψ x - s) * traceDensity (A x) (G x) +
        deriv (Mass.kappa χ) (ψ x - s) * traceDensity (A x) (P x)

def MatrixBands (ν : Measure X) (u ψ : X → ℝ) (χ : ℝ → ℝ) (μ : ℝ)
    (A U P G : X → Mat n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop,
    MatrixIntegrations ν u ψ χ s A U P G ∧ BandExpressions ν u ψ χ s C μ A U P G

variable {R : Type} [Ring R] {D : Calculus R} {I : Integration D}
    {v : Volume I ν u} {q : Level v ψ χ s}

theorem expressions_of_level {f : X → ℝ≥0∞}
    (hχ : Mass.Cutoff χ) (e : Evaluation q) (h : q.Bounds f C μ)
    (r : ∀ x, MatrixValues q x (A x) (U x) (P x) (G x)) :
    MatrixIntegrations ν u ψ χ s A U P G ∧ BandExpressions ν u ψ χ s C μ A U P G := by
  refine ⟨matrix_integrations e r,?_⟩
  have hf : f = fun x => ENNReal.ofReal (mixedDensity (A x) (U x) (U x)) := by
    funext x
    rw [h.density,(r x).bulk]
  subst f
  refine ⟨q.toBandData hχ h,fun x => ?_⟩
  obtain ⟨h₁,h₂⟩ := (r x).cutoffs e
  exact ⟨congrArg (u x * ·) h₁,h₂⟩

theorem MatrixBands.exists_data (h : MatrixBands ν u ψ χ μ A U P G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, Nonempty
      (Mass.BandData ν u ψ (mixedMass ν ψ χ A U s) C μ s) := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,he.mono fun _ hs => ⟨hs.2.choose⟩⟩

end DivisorNeighborhoods.Lecture
