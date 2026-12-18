module

public import Bridges.RegularNeighborhood

/-!
# One finite lift gives tangential vanishing on all high regular levels

Use the specified multiplicity bound in the fixed-height argument.
The lower orders and other choices of lifts play no role.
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

theorem regular_at_order (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    {A : Jet.DivisorData (E := E) Y m}
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj})
    (hY : IsCompact Y)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (B : EqualNormRefinement L C) (hc : Y ⊆ ⋃ i, V i)
    (τ : Flat.CenterGenerator Y C) {μ : ℕ} (hμ : β + 1 < (μ : ℝ))
    (ext : Extension τ (Ideals.orderFor m μ)) :
    ∃ K₀ : Set M, IsCompact K₀ ∧ Y ⊆ interior K₀ ∧ K₀ ⊆ U ∧
      (∀ z ∈ interior K₀ \ Y, complexRank E Φ z ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue E Φ (interior K₀ \ Y) s →
        ∀ z ∈ levelSet Φ (interior K₀ \ Y) s, TangentialZero E Φ z := by
  have P := B.presentation cover D H hA
  clear hA
  have hz := D.zero_set cover
  have hσ := D.section_continuous cover
  unfold Reference.radius at hg
  generalize D.sectionD cover = σ at P hz hσ hg
  subst Y
  exact fixed_neighborhood Ω.isKahler P τ hY hc hσ hU hu
    (fun _ hx => hΦ.at_point (hU.sdiff hY.isClosed) hx) hΦ.semipos ht hb hg hμ ext

end Equations
end DivisorNeighborhoods
