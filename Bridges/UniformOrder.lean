module

public import Bridges.JetOrder
public import Bridges.SectionForm
public import Bridges.VersionSeven
public import Bridges.Lemma42

/-!
# An upper bound independent of the comparison refinement

The bound on multiplicities is chosen once, before the potential,
the reference metric, and the comparison charts. At any integer μ > b+1
the first failed order is at most m(2μ+1)−1. No generator is required
to be compatible with a choice on another cover or at another order.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold ENNReal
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

namespace Equations

/-- A single bound for all equal-norm refinements. High rank may hold
only at points arbitrarily close to the support. -/
theorem uniform_obstruction (D : Equations Y L) (hY : IsCompact Y) :
    ∃ m : ℕ, 0 < m ∧
    ∀ (_ : Kahler.Form E M) (H : Reference L) (U : Set M) (Φ : M → ℝ) (β : ℝ) (μ : ℕ),
      IsOpen U → Y ⊆ U → SmoothPsh E Φ (U \ Y) → Tendsto Φ (punctured Y) atTop →
      0 < β → β + 1 < (μ : ℝ) →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H.radius cover D y ^ (-β)) →
      (∃ᶠ y in punctured Y, 2 ≤ complexRank E Φ y) →
      ∀ (R : Type) (V : R → Set M) (C : Flat.LineCocycle (E := E) V),
      EqualNormRefinement L C → Y ⊆ ⋃ i, V i →
      ∀ τ : Flat.CenterGenerator Y C, obstructionOrder τ ≤ (Ideals.orderFor m μ : ℝ≥0∞) := by
  obtain ⟨m,A,hA⟩ := D.divisor_data hY (fun x _ => mem_iUnion.mpr (cover x))
  refine ⟨m,A.positive,?_⟩
  intro Ω H U Φ β μ hU hu hΦ ht hb hμ hg hr R V C B hc τ
  have P := B.presentation cover D H hA
  have hz := D.zero_set cover
  have hσ := D.section_continuous cover
  unfold Reference.radius at hg
  generalize D.sectionD cover = σ at P hz hσ hg
  subst Y
  apply failed_iff_le.mp
  apply ambient_obstruction Ω.isKahler P τ hY hc hσ hU hu
    (fun _ hx => hΦ.at_point (hU.sdiff hY.isClosed) hx) hΦ.semipos ht hb hg hμ
  apply (hr.and_eventually (eventually_punctured hU hu)).mono
  rintro y ⟨hy,hy'⟩
  have hf := hΦ.at_point (hU.sdiff hY.isClosed) hy'
  exact ⟨hf,by rw [← hf.complexRank_eq]; exact hy⟩

end Equations

namespace VersionSeven
open ANNS.ManifoldExteriorDerivative
variable {I : Type} {Z : I → Set M}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → M) ⁻¹' Z i)}

/-- Version 7, Theorem 1.3(1), with an explicit upper bound for the
first obstruction. The Kähler form is given as a scalar section. -/
theorem first_obstruction (η : Section (E := E) (M := M) 2) (hη : IsKahlerSection η)
    (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (hr : ∀ y ∈ U \ Y, 2 ≤ complexRank E Φ y) :
    ∃ m : ℕ, 0 < m ∧ ∀ μ : ℕ, β + 1 < (μ : ℝ) →
      ∀ (R : Type) (a : Ueda.Flat.NeighborhoodCocycleExtension Y Z t R)
        (f : R → J) (hf : ∀ i, a.domain i ⊆ W (f i))
        (τ : Flat.CenterGenerator Y (Flat.comparison L a f hf)),
        0 < obstructionOrder τ ∧ obstructionOrder τ ≤ (Ideals.orderFor m μ : ℝ≥0∞) ∧
        (∀ k ≥ Ideals.orderFor m μ, IsEmpty (Extension τ k)) ∧ ¬ Assembly.InfiniteType τ := by
  obtain ⟨Ω,_⟩ := hη.realize
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := D.puncture_nonempty cover hne ho (Subset.rfl)
    exact hz' hz
  obtain ⟨m,hm,h⟩ := D.uniform_obstruction cover hY
  refine ⟨m,hm,?_⟩
  intro μ hμ R a f hf τ
  have h₁ := h Ω H U Φ β μ hU hu hΦ ht hb hμ hg
    ((eventually_punctured hU hu).frequently.mono hr) R _ _
    (EqualNormRefinement.comparison L a f hf) a.covers τ
  refine ⟨order_positive τ,h₁,fun _ hk => Extension.failure_mono hk (failed_iff_le.mpr h₁),?_⟩
  intro hI
  exact (lt_of_le_of_lt h₁ (ENNReal.natCast_lt_top _)).ne (obstructionOrder_eq_top.mpr hI)

end VersionSeven
end DivisorNeighborhoods
