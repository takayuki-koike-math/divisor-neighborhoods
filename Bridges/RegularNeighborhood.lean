module

public import Bridges.FixedLevels

/-!
# Passing from a punctured region to a smaller neighborhood

The rank estimate restricts to the new neighborhood directly. For
regularity we also need that no high level of the original region
meets the compact difference.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Forms Transfer Filter Set MeasureTheory Gluing
open Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {k : Background E M}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {J F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    {σ : ∀ y, V y} {h : ContinuousMetric F V} {U : Set M} {Φ : M → ℝ}
    {m μ : ℕ} {D : Jet.DivisorData (E := E) {y | σ y = 0} m} {β : ℝ}
open Asymptotics Assembly

theorem fixed_neighborhood (hk : k.IsKahler)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hU : IsOpen U) (hu : {y | σ y = 0} ⊆ U)
    (hΦ : ∀ y ∈ U \ {y | σ y = 0}, SmoothAt E Φ y)
    (hp : ∀ y ∈ U \ {y | σ y = 0}, ∀ v, 0 ≤ thetaEntry (levi E Φ y) v)
    (ht : Tendsto Φ (punctured {y | σ y = 0}) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured {y | σ y = 0},
      Φ y ≤ B * h.metricNorm y (σ y) ^ (-β))
    (hμ : β + 1 < (μ : ℝ)) (ext : Extension τ (Ideals.orderFor m μ)) :
    ∃ K₀ : Set M, IsCompact K₀ ∧ {y | σ y = 0} ⊆ interior K₀ ∧ K₀ ⊆ U ∧
      (∀ z ∈ interior K₀ \ {y | σ y = 0}, complexRank E Φ z ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue E Φ (interior K₀ \ {y | σ y = 0}) s →
        ∀ z ∈ levelSet Φ (interior K₀ \ {y | σ y = 0}) s, TangentialZero E Φ z := by
  let Y := {y | σ y = 0}
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_between hY (hU.inter (isOpen_iUnion L.isOpen))
    (subset_inter hu hc)
  let X := ↥(interior K \ Y)
  let p : X → M := Subtype.val
  have r : Region σ p K := Region.shrink hK hi
  have hreg : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z :=
    fun z hz hn => hΦ z ⟨(hsub hz).1,hn⟩
  have ht' : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop := by
    rw [← tendsto_map'_iff,r.map_nearZeros]
    exact ht
  have hg' : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β := by
    obtain ⟨B,_,hB⟩ := hg
    rw [← r.map_nearZeros,eventually_map] at hB
    refine isBigO_iff.mpr ⟨B,?_⟩
    filter_upwards [hB,ht'.eventually (eventually_ge_atTop 0)] with x hx hz
    have hpos := Real.rpow_pos_of_pos (Metric.radius_pos h σ p r.nonzero x) (-β)
    rw [Real.norm_of_nonneg hz,Order.power,Real.norm_of_nonneg hpos.le]
    exact hx
  obtain ⟨t,hr,hflat⟩ := r.fixed_levels hk P τ hY hc (fun x => (hsub (r.inside x)).2)
    hσ hreg (fun x => hp _ ⟨(hsub (r.inside x)).1,r.nonzero x⟩) ht' hb hμ hg' ext
  obtain ⟨B,hb',hbo,hyb⟩ := mem_nhdsSet.mp
    (eventually_inf_principal.mp (ht.eventually (eventually_gt_atTop t)))
  obtain ⟨K₀,hk₀,hi₀,hsub₀⟩ := exists_compact_between hY (isOpen_interior.inter hbo)
    (subset_inter hi hyb)
  have h0 : K₀ ⊆ U := hsub₀.trans (inter_subset_left.trans
    (interior_subset.trans (hsub.trans inter_subset_left)))
  have hrest : interior K₀ \ Y ⊆ interior K \ Y :=
    sdiff_subset_sdiff_left (interior_subset.trans (hsub₀.trans inter_subset_left))
  refine ⟨K₀,hk₀,hi₀,h0,?_,?_⟩
  · exact fun z hz => hr ⟨z,hrest hz⟩ (hb' (hsub₀ (interior_subset hz.1)).2 hz.2)
  have hcont : ContinuousOn Φ (U \ Y) :=
    fun y hy => (hΦ y hy).continuous.continuousWithinAt
  obtain ⟨d,hd⟩ := (hK.diff (isOpen_interior (s := K₀))).bddAbove_image
    (hcont.mono (sdiff_subset_sdiff (hsub.trans inter_subset_left) hi₀))
  filter_upwards [eventually_gt_atTop t,eventually_gt_atTop d] with s hs hs'
  intro hreg' z hz
  have hsrc (x : X) (hx : Φ (p x) = s) : p x ∈ interior K₀ \ Y := by
    refine ⟨?_,x.property.2⟩
    by_contra h
    exact hs'.not_ge (hd ⟨p x,⟨r.inside x,h⟩,hx⟩)
  exact hflat s hs (fun x hx => hreg' _ ⟨hsrc x hx,hx⟩) ⟨z,hrest hz.1⟩ hz.2

end DivisorNeighborhoods.Kahler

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

/-- Infinite type provides the one extension required by the fixed-height argument. -/
theorem regular_levels (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hu : Y ⊆ U) (hΦ : SmoothPsh E Φ (U \ Y))
    (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H.radius cover D y ^ (-β))
    (B : EqualNormRefinement L C) (hc : Y ⊆ ⋃ i, V i)
    (τ : Flat.CenterGenerator Y C) (hinf : ∀ j : ℕ, 1 ≤ j → Nonempty (Extension τ j)) :
    ∃ K₀ : Set M, IsCompact K₀ ∧ Y ⊆ interior K₀ ∧ K₀ ⊆ U ∧
      (∀ z ∈ interior K₀ \ Y, complexRank E Φ z ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue E Φ (interior K₀ \ Y) s →
        ∀ z ∈ levelSet Φ (interior K₀ \ Y) s, TangentialZero E Φ z := by
  obtain ⟨m,A,⟨P⟩,_⟩ := D.prepare cover H B hY hne
  obtain ⟨μ,hμ,hj⟩ := choose_order A.positive hb
  obtain ⟨ext⟩ := hinf _ hj
  have hz := D.zero_set cover
  have hσ := D.section_continuous cover
  unfold Reference.radius at hg
  generalize D.sectionD cover = σ at P hz hσ hg
  subst Y
  exact fixed_neighborhood Ω.isKahler P τ hY hc hσ hU hu
    (fun _ hx => hΦ.at_point (hU.sdiff hY.isClosed) hx) hΦ.semipos ht hb hg hμ ext

end Equations
end DivisorNeighborhoods
