module

public import Bridges.RegularNeighborhood

/-!
# Corollary 4.3

Use Lemma 4.2 and boundary Stokes for one fixed truncation, as in
version 7 in complex dimension at least two. Regular levels are
described by the ANNS smooth projection normal form in the ambient
complex charts.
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

theorem corollary_4_3 (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (a : Ueda.Flat.NeighborhoodCocycleExtension Y Z t R)
    (f : R → J) (hf : ∀ i, a.domain i ⊆ W (f i))
    (τ : Flat.CenterGenerator Y (Flat.comparison L a f hf))
    (hinf : ∀ j : ℕ, 1 ≤ j → Nonempty (Extension τ j)) :
    ∃ U₀ : Set M, IsOpen U₀ ∧ Y ⊆ U₀ ∧ IsCompact (closure U₀) ∧ closure U₀ ⊆ U ∧
      (∀ x ∈ U₀ \ Y, complexRank E Φ x ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue E Φ (U₀ \ Y) s →
        CompactLeviFlatLevel E Φ (U₀ \ Y) s := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  obtain ⟨K,hk,hi,hku,hr,hflat⟩ := Equations.regular_levels cover Ω D H hY hne hU hu hΦ
    ht hb hg (EqualNormRefinement.comparison L a f hf) a.covers τ hinf
  let U₀ := interior K
  have hcl : closure U₀ ⊆ K := closure_minimal interior_subset hk.isClosed
  have hsub' : U₀ \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (interior_subset.trans hku)
  refine ⟨U₀,isOpen_interior,hi,hk.of_isClosed_subset isClosed_closure hcl,hcl.trans hku,hr,?_⟩
  have hcont := hΦ.smooth.continuousOn
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hxi⟩ := cover x
  have hne' : ¬∀ᶠ z in 𝓝 x, z ∈ Y := by
    intro he
    apply D.nonzero i x hxi hx
    filter_upwards [he,(L.isOpen i).eventually_mem hxi] with z hz hzi
    exact (D.support i z hzi).mp hz
  have h₁ := levels_nonempty hY.isClosed isOpen_interior hi (hcont.mono hsub') ht hx hne'
  have h₂ := levels_compact hY.isClosed hU hcont ht hk hi hku
  filter_upwards [h₁,h₂,hflat] with s hns hcs hfs
  intro hreg
  refine ⟨hns,hcs,hreg,?_,?_⟩
  · intro z hz
    exact slice_of_regular (isOpen_interior.sdiff hY.isClosed) (hΦ.smooth.mono hsub') hz
      (hreg z hz)
  · exact hfs hreg

end VersionSeven
end DivisorNeighborhoods
