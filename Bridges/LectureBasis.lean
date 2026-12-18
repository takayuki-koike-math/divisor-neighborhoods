module

public import Bridges.Superlevels
public import Bridges.LectureTheorem

/-!
# A nonvacuous sequence in Corollary 4.3

The same shrunken neighborhood works throughout. No connectedness of the
level hypersurfaces is asserted.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Filter Set
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Lecture
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}

/-- Superlevels with their centers adjoined form a neighborhood basis
whose frontiers are nonempty compact Levi-flat hypersurfaces. -/
structure IsLeviFlatBasis (h : A.Pure n) (Φ : X → ℝ) (V Y : Set X) (t : ℕ → ℝ) : Prop where
  increasing : StrictMono t
  tends : Tendsto t atTop atTop
  positive : ∀ i, 0 < t i
  regular : letI := h.charted
    ∀ i, RegularValue (H n) Φ (V \ Y) (t i)
  open_sets : ∀ i, IsOpen (superlevel Φ V Y (t i))
  contains : ∀ i, Y ⊆ superlevel Φ V Y (t i)
  compact : ∀ i, IsCompact (closure (superlevel Φ V Y (t i)))
  inside : ∀ i, closure (superlevel Φ V Y (t i)) ⊆ V
  nested : ∀ i, closure (superlevel Φ V Y (t (i+1))) ⊆ superlevel Φ V Y (t i)
  basis : ∀ W ∈ 𝓝ˢ Y, ∀ᶠ i in atTop, closure (superlevel Φ V Y (t i)) ⊆ W
  boundary : ∀ i, frontier (superlevel Φ V Y (t i)) = levelSet Φ (V \ Y) (t i)
  geometry : ∀ i, let S := frontier (superlevel Φ V Y (t i))
    S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
      LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S

variable [SigmaCompactSpace X] (h : A.Pure n) {Y U V : Set X} {Φ : X → ℝ}

theorem basis_of_high_levels (hY : IsClosed Y) (hU : IsOpen U) (hV : IsOpen V)
    (hy : Y ⊆ V) (hk : IsCompact (closure V)) (hv : closure V ⊆ U)
    (ht : Tendsto Φ (punctured Y) atTop) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
      let S := levelSet Φ (V \ Y) s
      S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
        LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S) →
    ∃ t, IsLeviFlatBasis h Φ V Y t := by
  let := h.charted
  let := h.complex ∞
  intro hf hl
  have hs := hf.mono (sdiff_subset_sdiff_left (subset_closure.trans hv))
  have hc := hs.continuousOn
  obtain ⟨s,hinc,htop,hr⟩ := regular_sequence (hV.sdiff hY) hs
  have hi := high_closure_subset hU hY hf.continuousOn hk hv (hV.mem_nhdsSet.mpr hy)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (htop.eventually (hi.and hl))
  let t := fun i => s (i + N)
  have ht' : Tendsto t atTop atTop := htop.comp (tendsto_add_atTop_nat N)
  have hm : StrictMono t := fun _ _ hlt => hinc (Nat.add_lt_add_right hlt N)
  have hcl (i) : closure (superlevel Φ V Y (t i)) ⊆ V := (hN _ (Nat.le_add_left N i)).1
  have hfr (i) := frontier_superlevel hV hY hc ht (hcl i) (hr (i+N)).2
  refine ⟨t,hm,ht',fun i => (hr _).1,fun i => (hr _).2,
    fun i => open_superlevel hV hY hc ht _,fun _ => subset_superlevel hy,
    fun i => hk.of_isClosed_subset isClosed_closure ((hcl i).trans subset_closure),hcl,?_,?_,hfr,?_⟩
  · intro i z hz
    have hz' := hcl (i+1) hz
    refine ⟨hz',or_iff_not_imp_left.mpr fun hn => ?_⟩
    exact (hm (Nat.lt_succ_self i)).trans_le (le_of_mem_closure_superlevel hV hY hc hz hz' hn)
  · intro W hw
    exact ht'.eventually (high_closure_subset hU hY hf.continuousOn hk hv hw)
  · intro i
    rw [hfr i]
    exact (hN (i+N) (Nat.le_add_left N i)).2 (hr _).2

end Lecture

namespace VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Lecture Kahler Assembly Filter Set Ueda
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n) (a : Fundamental.Metric h)
    {Y U : Set X} {Φ : X → ℝ} {β : ℝ} {J : Type} {W : J → Set X}
    {I : Type} {Z : I → Set X}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' Z i)}
    {R : Type}

theorem levi_flat_basis_ANNS (ha : a.Kahler) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L),
      IsCompact Y → Y.Nonempty → IsOpen U → Y ⊆ U →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
      Tendsto Φ (punctured Y) atTop → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, Φ y ≤ B * H₀.radius cover D y ^ (-β)) →
      ∀ (p : Flat.NeighborhoodCocycleExtension Y Z t R)
        (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
        (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
        Assembly.InfiniteType τ →
        ∃ U₀ : Set X, IsOpen U₀ ∧ Y ⊆ U₀ ∧ IsCompact (closure U₀) ∧ closure U₀ ⊆ U ∧
          (∀ x ∈ U₀ \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
          ∃ s, IsLeviFlatBasis h Φ U₀ Y s := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ hY hne hU hu hs hp ht hb hg p j hj τ hi
  obtain ⟨V,ho,hy,hc,hv,hr,hl⟩ := corollary_4_3_ANNS h a ha cover D H₀ hY hne hU hu
    hs hp ht hb hg p j hj τ hi
  exact ⟨V,ho,hy,hc,hv,hr,basis_of_high_levels h hY.isClosed hU ho hy hc hv ht hs hl⟩

end VersionSeven
end DivisorNeighborhoods
