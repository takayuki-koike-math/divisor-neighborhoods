module

public import Bridges.Criterion

/-!
# Theorem 1.3(1) of version 7

M denotes the Kähler neighborhood fixed in the paper. L describes [D]
in holomorphic frames, D the local equations, and H the reference metric.
The first theorem uses the chosen flat extension and any specified
generating section of the comparison bundle on Y. The second constructs
an extension from the flat structure and identification on the center.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}

open Bundle
open scoped Bundle
variable (cover : ∀ x : M, ∃ i, x ∈ W i)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

variable {R : Type} {V : R → Set M} {C : Flat.LineCocycle (E := E) V}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M]
    {Φ : M → ℝ} {U : Set M} {β : ℝ}
open Kahler Assembly

variable {I : Type} {Z : I → Set M}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → M) ⁻¹' Z i)}

namespace VersionSeven

/-- Theorem 1.3(1) with the fixed flat extension and fixed generator.
The conclusion quantifies over all possible lifts at a single order. -/
theorem theorem_1_3_1 (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (a : Ueda.Flat.NeighborhoodCocycleExtension Y Z t R)
    (f : R → J) (hf : ∀ i, a.domain i ⊆ W (f i))
    (τ : Flat.CenterGenerator Y (Flat.comparison L a f hf))
    (hr : ∀ y ∈ U \ Y, 2 ≤ complexRank E Φ y) :
    ∃ j : ℕ, 1 ≤ j ∧ IsEmpty (Extension τ j) :=
  Equations.finite_type cover Ω D H hY hne hU hu hΦ ht hb hg
    (EqualNormRefinement.comparison L a f hf) a.covers τ hr

/-- Starting with the unitary flat structure and an identification on Y,
construct the common refinement, flat extension, and comparison generator.
The generator shown here comes from the supplied identification. -/
theorem from_flat_structure (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (hZ : ∀ i, IsOpen (Z i)) (hc : Y ⊆ ⋃ i, Z i)
    (ident : Flat.Identification Y Z t L)
    (hr : ∀ y ∈ U \ Y, 2 ≤ complexRank E Φ y) :
    ∃ (S : Type) (_ : Fintype S) (a : Ueda.Flat.NeighborhoodCocycleExtension Y Z t S)
      (f : S → J) (hf : ∀ i, a.domain i ⊆ W (f i))
      (τ : Flat.CenterGenerator Y (Flat.comparison L a f hf)),
      (∀ i, τ.a i = ident.a (a.source i) (f i)) ∧
      ∃ j : ℕ, 1 ≤ j ∧ IsEmpty (Extension τ j) := by
  obtain ⟨S,hS,a,f,hf,τ,hτ⟩ := Flat.exists_comparison L hY hZ hc
    (fun x _ => mem_iUnion.mpr (cover x)) ident
  exact ⟨S,hS,a,f,hf,τ,hτ,theorem_1_3_1 cover Ω D H hY hne hU hu hΦ ht hb hg a f hf τ hr⟩

/-- Rank and tangent conclusions of Corollary 4.3 on an actual punctured neighborhood. -/
theorem rank_near (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (a : Ueda.Flat.NeighborhoodCocycleExtension Y Z t R)
    (f : R → J) (hf : ∀ i, a.domain i ⊆ W (f i))
    (τ : Flat.CenterGenerator Y (Flat.comparison L a f hf))
    (hinf : ∀ j : ℕ, 1 ≤ j → Nonempty (Extension τ j)) :
    ∀ᶠ y in punctured Y, complexRank E Φ y ≤ 1 ∧ RegularFlat E Φ y :=
  Equations.rank_near cover Ω D H hY hne hU hu hΦ ht hb hg
    (EqualNormRefinement.comparison L a f hf) a.covers τ hinf

end VersionSeven
end DivisorNeighborhoods
