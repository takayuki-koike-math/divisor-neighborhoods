module

public import Bridges.PrimitiveV7Frames

/-!
# A smooth primitive with prescribed divisor order

This records an actual form near the entire divisor, including the
conjugacy relation, divisibility and the exterior derivative. The
extension of the primitive can be supported in any given neighborhood.
Exactness is asserted only near Y.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Primitive
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open Kahler Exterior ANNS ManifoldExteriorDerivative
attribute [local instance] realStructure

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y O : Set M} {J : Type} {W : J → Set M} {w : J → M → ℂ}
    {q : ℕ} {θ : Section (E := E) (M := M) 2}

def WithOrder (Y O : Set M) (W : J → Set M) (w : J → M → ℂ) (q : ℕ)
    (θ : Section (E := E) (M := M) 2) : Prop :=
  ∃ η ξ : Section (E := E) (M := M) 1, Smooth η ∧ Smooth ξ ∧
    (∀ x v, ξ x v = conj (η x v)) ∧
    (∃ K : Set M, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, η x = 0) ∧
    (∀ y ∈ Y, ∀ j, y ∈ W j → DivisibleAt (w j) q η y) ∧
    ExactNear Y θ (η + ξ)

open ManifoldSimplexCurrents

/-- Forget the extension away from Y and exhibit the smooth ANNS
representative of the sum. -/
theorem WithOrder.smoothD [SigmaCompactSpace M] (h : WithOrder Y O W w q θ) :
    ∃ (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
      (f : SmoothForms (m := 1) C) (V : Set M), IsOpen V ∧ Y ⊆ V ∧
      (∀ x v, conj (scalarForm C f x v) = scalarForm C f x v) ∧
      ∀ x ∈ V, θ x = (2 * Real.pi)⁻¹ • scalarForm C (ManifoldExteriorDerivative.smoothD C f) x := by
  obtain ⟨η,ξ,hη,hξ,hconj,_,_,he⟩ := h
  obtain ⟨C,f,V,hf,ho,hsub,hd⟩ := he.smoothD (hη.add hξ)
  refine ⟨C,f,V,ho,hsub,?_,hd⟩
  rw [hf]
  intro x v
  change conj (η x v + ξ x v) = η x v + ξ x v
  rw [hconj,map_add,starRingEnd_self_apply,add_comm]

end DivisorNeighborhoods.Primitive

namespace DivisorNeighborhoods.EqualNormRefinement
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open Kahler Exterior ANNS ManifoldExteriorDerivative Connection Gluing Primitive
attribute [local instance] Primitive.realStructure

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) (D : Equations Y L) (H : Reference L)
    {I : Type} {V : I → Set M} {C : Flat.LineCocycle (E := E) V}
    {m q : ℕ} {A : Jet.DivisorData (E := E) Y m}
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj})
    (B : EqualNormRefinement L C) (a : Assembly.Adapted C A q) (R : Partition a)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {O : Set M}

theorem corrected_primitive (hq : 0 < q) (hY : IsCompact Y) (hO : IsOpen O) (ho : Y ⊆ O) :
    WithOrder Y O W D.w q ((B.corrected cover D H hA a R).curvatureForm cover) := by
  let P := B.presentation cover D H hA
  have hz (y : Y) : D.sectionD cover y = 0 :=
    (D.zero_set cover ▸ y.property : y.val ∈ {x | D.sectionD cover x = 0})
  obtain ⟨η,ξ,hη,hξ,hc,hK,hr⟩ := R.glue P hq hY hz hO ho
  exact ⟨η,ξ,hη,hξ,hc,hK,B.original_equation cover D H hA a R hq hr,
    exact_of_charts (hη.add hξ) (B.corrected_chart cover D H hA a R hq hr)⟩

end DivisorNeighborhoods.EqualNormRefinement
