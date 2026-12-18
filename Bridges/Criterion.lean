module

public import Bridges.Intrinsic
public import Bridges.Theorem13
public import Bridges.Presentation
public import Bridges.Levi

/-!
# Theorem 1.3(1) and the rank estimate in the comparison frames

Inputs are local equations, the reference metric in the original frames,
a Kähler form in ANNS, the smooth plurisubharmonic function on the
punctured neighborhood and the comparison with a fixed generator.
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

namespace Equations

/-- A single finite order suffices. The same order works for every
generator on this comparison cover. -/
theorem rank_at_one_order (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (B : EqualNormRefinement L C) (hc : Y ⊆ ⋃ i, V i) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ τ : Flat.CenterGenerator Y C, Extension τ j →
      ∀ᶠ y in punctured Y, complexRank E Φ y ≤ 1 ∧ RegularFlat E Φ y := by
  obtain ⟨m,A,⟨P⟩,_⟩ := D.prepare cover H B hY hne
  obtain ⟨μ,hμ,hj⟩ := choose_order A.positive hb
  have hz := D.zero_set cover
  have hσ := D.section_continuous cover
  unfold Reference.radius at hg
  generalize D.sectionD cover = σ at P hz hσ hg
  subst Y
  refine ⟨_,hj,?_⟩
  intro τ ext
  have hl := rank_of_extension Ω.isKahler P τ hY hc hσ hU hu
    (fun _ hx => hΦ.at_point (hU.sdiff hY.isClosed) hx) hΦ.semipos ht hb hg hμ ext
  filter_upwards [hl] with y hy
  obtain ⟨hf,hf'⟩ := hy
  rwa [hf.complexRank_eq]

/-- The high-rank condition from v7 produces a failed extension for any
fixed choice of generator. -/
theorem finite_type (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (B : EqualNormRefinement L C) (hc : Y ⊆ ⋃ i, V i)
    (τ : Flat.CenterGenerator Y C) (hr : ∀ y ∈ U \ Y, 2 ≤ complexRank E Φ y) :
    ∃ j : ℕ, 1 ≤ j ∧ IsEmpty (Extension τ j) := by
  have hnb : (punctured Y).NeBot := by
    apply punctured_nontrivial.mpr
    intro ho
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi⟩ := cover x
    apply D.nonzero i x hi hx
    filter_upwards [ho.eventually_mem hx,(L.isOpen i).eventually_mem hi] with y hy hi'
    exact (D.support i y hi').mp hy
  obtain ⟨j,hj,h⟩ := rank_at_one_order cover Ω D H hY hne hU hu hΦ ht hb hg B hc
  refine ⟨j,hj,⟨fun ext => ?_⟩⟩
  obtain ⟨y,hy,hlo,_⟩ := ((eventually_punctured hU hu).and (h τ ext)).exists
  exact (show 1 < complexRank E Φ y from hr y hy).not_ge hlo

theorem rank_near (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (B : EqualNormRefinement L C) (hc : Y ⊆ ⋃ i, V i)
    (τ : Flat.CenterGenerator Y C)
    (hinf : ∀ j : ℕ, 1 ≤ j → Nonempty (Extension τ j)) :
    ∀ᶠ y in punctured Y, complexRank E Φ y ≤ 1 ∧ RegularFlat E Φ y := by
  obtain ⟨j,hj,h⟩ := rank_at_one_order cover Ω D H hY hne hU hu hΦ ht hb hg B hc
  exact (hinf j hj).elim (h τ)

end Equations
end DivisorNeighborhoods
