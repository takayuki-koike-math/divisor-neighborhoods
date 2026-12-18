module

public import Bridges.Punctured

/-!
# Theorem 1.3(1) on the ambient Kähler neighborhood

Here U is any open neighborhood of the support. Values of Φ outside its
punctured part do not enter the argument. No regularity of the support
and no compatibility between different orders of extension is used.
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

/-- One extension at the order from §4 forces rank at most one near the
support. This only uses the upper bound on Φ, as in v7. -/
theorem rank_of_extension (hk : k.IsKahler)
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
    ∀ᶠ y in punctured {y | σ y = 0}, ∃ hf : SmoothAt E Φ y, hf.leviRank ≤ 1 ∧ RegularFlat E Φ y := by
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
  obtain ⟨t,he⟩ := r.high_levels hk P τ hY hc (fun x => (hsub (r.inside x)).2)
    hσ hreg (fun x => hp _ ⟨(hsub (r.inside x)).1,r.nonzero x⟩) ht' hb hμ hg' ext
  rw [← r.map_nearZeros,eventually_map]
  exact (ht'.eventually (eventually_gt_atTop t)).mono fun x hx =>
    ⟨hreg _ (r.inside x) (r.nonzero x),he x hx⟩

/-- The quantitative obstruction with high-rank points arbitrarily near Y. -/
theorem ambient_obstruction (hk : k.IsKahler)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hU : IsOpen U) (hu : {y | σ y = 0} ⊆ U)
    (hΦ : ∀ y ∈ U \ {y | σ y = 0}, SmoothAt E Φ y)
    (hp : ∀ y ∈ U \ {y | σ y = 0}, ∀ v, 0 ≤ thetaEntry (levi E Φ y) v)
    (ht : Tendsto Φ (punctured {y | σ y = 0}) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured {y | σ y = 0},
      Φ y ≤ B * h.metricNorm y (σ y) ^ (-β))
    (hμ : β + 1 < (μ : ℝ)) (hr : ∃ᶠ y in punctured {y | σ y = 0}, ∃ hf : SmoothAt E Φ y, 1 < hf.leviRank) :
    IsEmpty (Extension τ (Ideals.orderFor m μ)) := by
  constructor
  intro ext
  obtain ⟨y,⟨_,hy⟩,⟨_,hy',_⟩⟩ := (hr.and_eventually
    (rank_of_extension hk P τ hY hc hσ hU hu hΦ hp ht hb hg hμ ext)).exists
  exact hy.not_ge hy'

/-- A sufficient condition slightly weaker than the rank condition of v7. -/
theorem finite_type_frequently (hk : k.IsKahler)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hU : IsOpen U) (hu : {y | σ y = 0} ⊆ U)
    (hΦ : ∀ y ∈ U \ {y | σ y = 0}, SmoothAt E Φ y)
    (hp : ∀ y ∈ U \ {y | σ y = 0}, ∀ v, 0 ≤ thetaEntry (levi E Φ y) v)
    (ht : Tendsto Φ (punctured {y | σ y = 0}) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured {y | σ y = 0},
      Φ y ≤ B * h.metricNorm y (σ y) ^ (-β))
    (hr : ∃ᶠ y in punctured {y | σ y = 0}, ∃ hf : SmoothAt E Φ y, 1 < hf.leviRank) :
    ∃ j : ℕ, 1 ≤ j ∧ IsEmpty (Extension τ j) := by
  obtain ⟨μ,hμ,hj⟩ := choose_order D.positive hb
  exact ⟨_,hj,ambient_obstruction hk P τ hY hc hσ hU hu hΦ hp ht hb hg hμ hr⟩

/-- The rank and tangential assertions of Corollary 4.3 for the ambient punctured filter. -/
theorem ambient_rank_near (hk : k.IsKahler)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hU : IsOpen U) (hu : {y | σ y = 0} ⊆ U)
    (hΦ : ∀ y ∈ U \ {y | σ y = 0}, SmoothAt E Φ y)
    (hp : ∀ y ∈ U \ {y | σ y = 0}, ∀ v, 0 ≤ thetaEntry (levi E Φ y) v)
    (ht : Tendsto Φ (punctured {y | σ y = 0}) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured {y | σ y = 0},
      Φ y ≤ B * h.metricNorm y (σ y) ^ (-β))
    (hinf : ∀ j : ℕ, 1 ≤ j → Nonempty (Extension τ j)) :
    ∀ᶠ y in punctured {y | σ y = 0}, ∃ hf : SmoothAt E Φ y, hf.leviRank ≤ 1 ∧ RegularFlat E Φ y := by
  obtain ⟨μ,hμ,hj⟩ := choose_order D.positive hb
  obtain ⟨ext⟩ := hinf _ hj
  exact rank_of_extension hk P τ hY hc hσ hU hu hΦ hp ht hb hg hμ ext

end DivisorNeighborhoods.Kahler
