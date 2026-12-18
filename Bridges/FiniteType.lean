module

public import Bridges.Tangential

/-!
# Theorem 1.3(1), from one Kähler realization on the punctured domain

No estimates, spectral data, cutoff levels or top wedge identities are
inputs. The rank assumption concerns the original potential. It suffices
that rank at least two occurs arbitrarily close to the divisor.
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

variable {E M X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model n) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {A : Type} {c : A → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model n)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : X → M} {ν : Measure X} {k : Background E M} {b : E ≃ₗ[ℂ] (ι → ℂ)}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [OpensMeasurableSpace X] [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    {J F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    {σ : ∀ y, V y} {h : ContinuousMetric F V} {K : Set M} {Φ : M → ℝ}
    {m μ : ℕ} {D : Jet.DivisorData (E := E) {y | σ y = 0} m} {β : ℝ}
open Asymptotics Assembly


/-- At one explicit order, the extension would force rank at most one
on the entire affine part of a suitable truncation. -/
theorem high_levels (model : Model C p ν k b) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hμ : β + 1 < (μ : ℝ))
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (ext : Extension τ (Ideals.orderFor m μ)) :
    ∃ t : ℝ, ∀ x, t < Φ (p x) → (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank ≤ 1 ∧
      RegularFlat E Φ (p x) := by
  have hreg : Regular E p Φ := fun x => hΦ (p x) (r.inside x) (r.nonzero x)
  have hcont : ContinuousOn Φ (K \ {y | σ y = 0}) :=
    fun y hy => (hΦ y hy.1 hy.2).continuous.continuousWithinAt
  obtain ⟨c₀,hc₀,ho⟩ := r.threshold hcont
  refine ⟨c₀ + 1,?_⟩
  intro x hx
  apply (hreg x).high (hp x) _ hx
  intro t ht'
  by_cases hn : 2 ≤ Fintype.card ι
  · have ht₀ : 0 < t := hc₀.trans_le ht'
    have ho' : OuterBound σ p K Φ t := fun y hy hz hty => ho y hy hz (ht'.trans hty)
    exact (wedge_zero_rank_le_one model hn r P τ hY hc hw hσ hreg hcont hp ht
      hb hg ext ht₀ ho' hμ x).2
  · exact ((hreg x).truncate_real t).dim_le b |>.trans (by omega)

theorem rank_bound (model : Model C p ν k b) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hμ : β + 1 < (μ : ℝ))
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (ext : Extension τ (Ideals.orderFor m μ)) :
    ∃ t : ℝ, ∀ x, t < Φ (p x) → (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank ≤ 1 := by
  obtain ⟨t,ht'⟩ := high_levels model r P τ hY hc hw hσ hΦ hp ht hb hμ hg ext
  exact ⟨t,fun x hx => (ht' x hx).1⟩

/-- An obstruction at the explicit order used in §4. -/
theorem obstruction (model : Model C p ν k b) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hμ : β + 1 < (μ : ℝ))
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (hr : ∃ᶠ x in Metric.nearZeros σ p, 1 < (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank) :
    IsEmpty (Extension τ (Ideals.orderFor m μ)) := by
  constructor
  intro ext
  obtain ⟨t,hu⟩ := rank_bound model r P τ hY hc hw hσ hΦ hp ht hb hμ hg ext
  obtain ⟨x,hx,htx⟩ := (hr.and_eventually (ht.eventually (eventually_gt_atTop t))).exists
  exact hx.not_ge (hu x htx)

/-- Choose one positive order using the strict exponent margin of v7. -/
theorem choose_order {m : ℕ} {β : ℝ} (hm : 0 < m) (hb : 0 < β) :
    ∃ μ : ℕ, β + 1 < (μ : ℝ) ∧ 1 ≤ Ideals.orderFor m μ := by
  obtain ⟨μ,hμ⟩ := exists_nat_gt (β + 1)
  have hμ' : 0 < μ := by exact_mod_cast (show (0 : ℝ) < μ by linarith)
  have hj : 1 ≤ Ideals.orderFor m μ := by
    have hmul := Nat.mul_le_mul_right (2 * μ + 1) (show 1 ≤ m from hm)
    rw [one_mul] at hmul
    unfold Ideals.orderFor
    omega
  exact ⟨μ,hμ,hj⟩

/-- The finite-type conclusion with the one-sided growth hypothesis of v7. -/
theorem finite_type (model : Model C p ν k b) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in Metric.nearZeros σ p,
      Φ (p x) ≤ B * Metric.radius h σ p x ^ (-β))
    (hr : ∃ᶠ x in Metric.nearZeros σ p, 1 < (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank) :
    ∃ j : ℕ, 1 ≤ j ∧ IsEmpty (Extension τ j) := by
  obtain ⟨μ,hμ,hj⟩ := choose_order D.positive hb
  refine ⟨_,hj,obstruction model r P τ hY hc hw hσ hΦ hp ht hb hμ ?_ hr⟩
  obtain ⟨B,_,hB⟩ := hg
  refine isBigO_iff.mpr ⟨B,?_⟩
  filter_upwards [hB,ht.eventually (eventually_ge_atTop 0)] with z hz hz'
  have hpw := Real.rpow_pos_of_pos (Metric.radius_pos h σ p r.nonzero z) (-β)
  rw [Real.norm_of_nonneg hz',Order.power,Real.norm_of_nonneg hpw.le]
  exact hz

/-- The rank conclusion of the vanishing corollary, with no rank hypothesis. -/
theorem rank_near (model : Model C p ν k b) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in Metric.nearZeros σ p,
      Φ (p x) ≤ B * Metric.radius h σ p x ^ (-β))
    (hinf : ∀ j : ℕ, 1 ≤ j → Nonempty (Extension τ j)) :
    ∀ᶠ x in Metric.nearZeros σ p, (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank ≤ 1 := by
  by_contra hbad
  have hr : ∃ᶠ x in Metric.nearZeros σ p,
      1 < (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank := by
    exact fun hh => hbad (hh.mono fun _ hx => le_of_not_gt hx)
  obtain ⟨j,hj,he⟩ := finite_type model r P τ hY hc hw hσ hΦ hp ht hb hg hr
  exact (hinf j hj).elim he.false

end DivisorNeighborhoods.Kahler
