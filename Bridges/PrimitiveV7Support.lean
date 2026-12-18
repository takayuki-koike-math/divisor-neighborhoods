module

public import Bridges.PrimitiveV7Divisor

/-!
# A correction supported in an arbitrary neighborhood of Y

Multiplication of all partition coefficients by the same cutoff
interpolates the logarithm of the ratio of the squared metrics.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gluing.Partition
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open Primitive
attribute [local instance] Primitive.realStructure
variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W}
    {m q : ℕ} {D : Jet.DivisorData (E := E) Y m} {A : Assembly.Adapted L D q}
    (R : Partition A)

variable {O : Set M}

def Inside (R : Partition A) (O : Set M) : Prop :=
  ∃ K : Set M, IsCompact K ∧ K ⊆ O ∧ ∀ k, tsupport (R.ρ k) ⊆ K

theorem mul_support {X : Type} [TopologicalSpace X] (r f : X → ℝ) :
    tsupport (fun x => r x * f x) ⊆ tsupport r ∩ tsupport f := by
  refine closure_minimal ?_ ((isClosed_tsupport r).inter (isClosed_tsupport f))
  intro x hx
  have hn : r x * f x ≠ 0 := hx
  exact ⟨subset_closure (left_ne_zero_of_mul hn),subset_closure (right_ne_zero_of_mul hn)⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem exists_inside (A : Assembly.Adapted L D q) (hY : IsCompact Y) (hO : IsOpen O)
    (ho : Y ⊆ O) : ∃ R : Partition A, R.Inside O := by
  obtain ⟨P⟩ := exists_partition hY A
  obtain ⟨r,hr,hK,hsub,h₁,_⟩ := cutoff_inside (E := E) hY hO ho
  let ρ := fun k x => r x * P.ρ k x
  have hρ (k : ↥A.active) : tsupport (ρ k) ⊆ A.U k.val :=
    fun _ hx => P.sub k (mul_support r _ hx).2
  have hs (y : M) (hy : y ∈ Y) : ∀ᶠ z in 𝓝 y, ∑ k, ρ k z = 1 := by
    filter_upwards [h₁ y hy,P.one y hy] with z hz hp
    simpa only [ρ,hz,one_mul] using hp
  exact ⟨⟨ρ,fun k => hr.mul (P.smooth k),hρ,hs⟩,
    tsupport r,hK,hsub,fun k _ hx => (mul_support r (P.ρ k) hx).1⟩

end DivisorNeighborhoods.Gluing.Partition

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

omit [FiniteDimensional ℂ E] in
theorem corrected_outside {O : Set M} (hr : R.Inside O) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ O ∧
      ∀ x ∉ K, ∀ i, (B.corrected cover D H hA a R).r i x = H.r i x := by
  obtain ⟨K,hK,ho,ht⟩ := hr
  refine ⟨K,hK,ho,?_⟩
  intro x hx i
  let P := B.presentation cover D H hA
  have hz (k : ↥a.active) : R.ρ k x = 0 := by
    by_contra hn
    exact hx (ht k (subset_closure hn))
  change Real.exp (P.correction a R x) * H.r i x = H.r i x
  simp [Presentation.correction,hz]

end DivisorNeighborhoods.EqualNormRefinement
