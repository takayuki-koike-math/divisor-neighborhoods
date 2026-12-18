module

public import Bridges.LeviRank

/-!
# The smooth plurisubharmonicity and rank hypotheses

Use the real differential in complex coordinates with the normalization
of v7. Compute the complex rank via the ANNS Hermitian matrix convention.
On smooth functions it agrees with the dimension of the range and hence
does not depend on the chosen complex basis.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Φ : M → ℝ} {U : Set M} {x : M}
open Coefficients

/-- A smooth real function with semipositive Levi form on U. -/
structure SmoothPsh (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [ChartedSpace E M] (Φ : M → ℝ) (U : Set M) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ Φ U
  semipos : ∀ x ∈ U, ∀ v, 0 ≤ thetaEntry (levi E Φ x) v

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] in
theorem SmoothPsh.at_point (h : SmoothPsh E Φ U) (ho : IsOpen U) (hx : x ∈ U) :
    SmoothAt E Φ x := Coordinates.smooth_pull (h.smooth.contMDiffAt (ho.mem_nhds hx))

def leviMatrix {ι : Type} [Fintype ι] (b : E ≃ₗ[ℂ] (ι → ℂ))
    (Φ : M → ℝ) (x : M) : Matrix ι ι ℂ :=
  let e := Module.Basis.ofEquivFun b
  fun i j => Real11.polar (levi E Φ x) (e j) (e i)

/-- Evaluated only at points where Φ is smooth. -/
def complexRank (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ChartedSpace E M] (Φ : M → ℝ) (x : M) :=
  (leviMatrix (Module.finBasis ℂ E).equivFun Φ x).rank

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
theorem SmoothAt.matrix_rank {ι : Type} [Fintype ι] (h : SmoothAt E Φ x)
    (b : E ≃ₗ[ℂ] (ι → ℂ)) :
    (leviMatrix b Φ x).rank = h.leviRank :=
  h.real.matrix_rank b

omit [FiniteDimensional ℝ E] in
theorem SmoothAt.complexRank_eq (h : SmoothAt E Φ x) :
    complexRank E Φ x = h.leviRank := h.matrix_rank _

omit [FiniteDimensional ℝ E] in
theorem SmoothAt.rank_in_basis {ι : Type} [Fintype ι] (h : SmoothAt E Φ x)
    (b : E ≃ₗ[ℂ] (ι → ℂ)) : (leviMatrix b Φ x).rank = complexRank E Φ x :=
  (h.matrix_rank b).trans h.complexRank_eq.symm

end DivisorNeighborhoods.Kahler
