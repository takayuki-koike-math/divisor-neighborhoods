module

public import Bridges.BandRealization

/-!
# From the matrix inequalities to vanishing on the manifold

Pass from the extended integral to pointwise vanishing at the endpoint.
The square coefficient is smooth as a top-form coefficient even though
the chosen diagonalizing frames need not vary continuously.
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


variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X] [BorelSpace X]
    [IsManifold 𝓘(ℂ,H n) ∞ M] {p : X → M} {ν : Measure X} {u f : M → ℝ}
    {χ : ℝ → ℝ} {μ β : ℝ}

/-- No integrability of the total mass is assumed. -/
theorem zero_of_uniform (Ω : Kahler.Form (H n) M) (hn : 2 ≤ n)
    (hv : Ω.IsVolume p ν) (hcont : Continuous p)
    (hu : Regular (H n) p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi (H n) u (p x)) v)
    (hψ : Measurable (f ∘ p)) (hχ : Mass.Cutoff χ)
    (h : UniformBands ν (u ∘ p) (f ∘ p) χ μ β (matrixField Ω.toBackground p)
      (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p))
    (hgap : β + 1 ≤ μ) :
    Ω.ZeroMass p u ν := by
  have : IsFiniteMeasure ν := hv.1
  have hm := h.tendsto_zero hψ hgap
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  have hc := hv.continuous_coefficient hcont hn' hu
  have he : Ω.squareCoefficient u ∘ p = fun x => mixedDensity (matrixField Ω.toBackground p x)
      (hessianMatrix n u (p x)) (hessianMatrix n u (p x)) :=
    funext fun x => squareCoefficient_trace Ω hn (hu x)
  rw [he] at hc
  apply zero_of_matrix Ω hn hv hcont hu hp
  exact tendsto_nhds_unique (Mass.truncated_tendsto hc.measurable.ennreal_ofReal hψ hχ) hm

end DivisorNeighborhoods.Lecture
