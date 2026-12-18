module

public import Bridges.ManifoldMetric
public import Bridges.UnitAxes

/-!
# Estimates in terms of the reference radius (v7, equation (4.5))

Evaluate the moving-band estimates with the center of the band equal
to the weight at the point. The fixed reference metric controls both
powers of the exponential. The finite chart family is chosen once.
-/

@[expose] public section
noncomputable section

open Set Filter Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff

namespace DivisorNeighborhoods.Gluing.Presentation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem powers {a b r t : ℝ} (μ : ℕ) (ha : 0 < a) (hr : 0 < r)
    (hl : a * r ^ 2 ≤ Real.exp (-t)) (hu : Real.exp (-t) ≤ b * r ^ 2) :
    Real.exp t ≤ a⁻¹ * (r ^ 2)⁻¹ ∧
    Real.exp (-(μ : ℝ) * t) ≤ b ^ μ * r ^ (2 * μ) := by
  constructor
  · calc
      Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (a * r ^ 2)⁻¹ := inv_anti₀ (by positivity) hl
      _ = _ := by rw [mul_inv_rev, mul_comm]
  · rw [neg_mul, ← mul_neg, Real.exp_natCast_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hu _

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {W : J → Set M} {L : Flat.LineCocycle (E := E) W} {m μ : ℕ}
  {X F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {σ : ∀ y, V y} {p : X → M} {h : ContinuousMetric F V} {K : Set M}
  {D : Jet.DivisorData (E := E) {y | σ y = 0} m}
  (P : Presentation D L h σ) (A : Assembly.Adapted L D (2 * μ + 1)) (R : Partition A)

/-- The three inequalities of (4.5) with an auxiliary neighborhood and
a prescribed lower bound for the constant in each chosen coordinate chart. -/
theorem reference_bounds_on (hY : IsCompact {y | σ y = 0})
    (hK : IsCompact K) (hpK : ∀ x, p x ∈ K) (hne : ∀ x, σ (p x) ≠ 0)
    (U : {y | σ y = 0} → Set M) (hU : ∀ y, U y ∈ 𝓝 y.val)
    (r : {y | σ y = 0} → ℝ) :
    ∃ (s : Finset {y | σ y = 0}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ᶠ x in Metric.nearZeros σ p, ∃ y ∈ s, r y ≤ C ∧ p x ∈ U y ∧
        p x ∈ (chartAt E y.val).source ∧
        c * Metric.radius h σ p x ^ 2 ≤ Real.exp (-Metric.logWeight (P.metric A R) σ p x) ∧
        Real.exp (-Metric.logWeight (P.metric A R) σ p x) ≤ C * Metric.radius h σ p x ^ 2 ∧
        ‖G E (P.metric A R) σ y (p x)‖ ^ 2 ≤ C * (Metric.radius h σ p x ^ 2)⁻¹ ∧
        ‖T E (P.metric A R) σ y (p x)‖ ≤ C * Metric.radius h σ p x ^ (2 * μ) := by
  obtain ⟨a,b,ha,hb,hab⟩ := Metric.squared_comparison (P.metric A R) h σ p hK hpK hne
  obtain ⟨s,B,hB,hs⟩ := P.uniform A R hY (fun y => y.property) U hU r
  let C := max (max b B) (max (B * a⁻¹) (B * b ^ μ))
  have hbC : b ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have haC : B * a⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hμC : B * b ^ μ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨s,a,C,ha,hb.trans_le hbC,?_⟩
  have ht : Tendsto p (Metric.nearZeros σ p) (𝓝ˢ {y | σ y = 0}) := tendsto_comap
  filter_upwards [ht.eventually hs] with x hx
  obtain ⟨y,hy,hr,hU',hsrc,hbound⟩ := hx
  obtain ⟨hl,hu⟩ := hab x
  obtain ⟨hg,hθ⟩ := hbound (Metric.logWeight (P.metric A R) σ p x) (hne x)
    (by simp [Metric.logWeight, Metric.radius])
  obtain ⟨hgi,hθi⟩ := powers μ ha (Metric.radius_pos h σ p hne x) hl hu
  refine ⟨y,hy,hr.trans hBC,hU',hsrc,hl,
    hu.trans (mul_le_mul_of_nonneg_right hbC (sq_nonneg _)),?_,?_⟩
  · refine hg.trans ((mul_le_mul_of_nonneg_left hgi hB).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right haC (by positivity)
  · refine hθ.trans ((mul_le_mul_of_nonneg_left hθi hB).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hμC (pow_nonneg (Metric.radius_pos h σ p hne x).le _)

/-- Equation (4.5) for the operator norms in a finite set of charts. -/
theorem reference_bounds (hY : IsCompact {y | σ y = 0})
    (hK : IsCompact K) (hpK : ∀ x, p x ∈ K) (hne : ∀ x, σ (p x) ≠ 0) :
    ∃ (s : Finset {y | σ y = 0}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ᶠ x in Metric.nearZeros σ p, ∃ y ∈ s, p x ∈ (chartAt E y.val).source ∧
        c * Metric.radius h σ p x ^ 2 ≤ Real.exp (-Metric.logWeight (P.metric A R) σ p x) ∧
        Real.exp (-Metric.logWeight (P.metric A R) σ p x) ≤ C * Metric.radius h σ p x ^ 2 ∧
        ‖G E (P.metric A R) σ y (p x)‖ ^ 2 ≤ C * (Metric.radius h σ p x ^ 2)⁻¹ ∧
        ‖T E (P.metric A R) σ y (p x)‖ ≤ C * Metric.radius h σ p x ^ (2 * μ) := by
  obtain ⟨s,c,C,hc,hC,hs⟩ := P.reference_bounds_on A R hY hK hpK hne
    (fun _ => univ) (fun _ => univ_mem) (fun _ => 0)
  refine ⟨s,c,C,hc,hC,?_⟩
  filter_upwards [hs] with x hx
  obtain ⟨y,hy,_,_,hxy⟩ := hx
  exact ⟨y,hy,hxy⟩

/-- Equation (4.5) on vectors of length at most one in the metric ω.
For the curvature, the two arguments of the alternating form can vary
independently. No choice of orthonormal frames enters the constants. -/
theorem reference_bounds_unit (hY : IsCompact {y | σ y = 0})
    (hK : IsCompact K) (hpK : ∀ x, p x ∈ K) (hne : ∀ x, σ (p x) ≠ 0)
    (lengths : ∀ y : {y | σ y = 0}, Coefficients.Length E y.val) :
    ∃ (s : Finset {y | σ y = 0}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ᶠ x in Metric.nearZeros σ p, ∃ y ∈ s, p x ∈ (chartAt E y.val).source ∧
        c * Metric.radius h σ p x ^ 2 ≤ Real.exp (-Metric.logWeight (P.metric A R) σ p x) ∧
        Real.exp (-Metric.logWeight (P.metric A R) σ p x) ≤ C * Metric.radius h σ p x ^ 2 ∧
        (∀ v : E, (lengths y).size (p x) v ≤ 1 →
          ‖G E (P.metric A R) σ y (p x) v‖ ^ 2 ≤ C * (Metric.radius h σ p x ^ 2)⁻¹) ∧
        (∀ v : Fin 2 → E, (∀ k, (lengths y).size (p x) (v k) ≤ 1) →
          ‖T E (P.metric A R) σ y (p x) v‖ ≤ C * Metric.radius h σ p x ^ (2 * μ)) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  choose r hr hb using fun y => (lengths y).bound
  let U := fun y => {z | ∀ v : E, (lengths y).size z v ≤ 1 → ‖v‖ ≤ r y}
  obtain ⟨s,c,B,hc,hB,hs⟩ := P.reference_bounds_on A R hY hK hpK hne U hb r
  let C := max B (B * B ^ 2)
  have hBC : B ≤ C := le_max_left _ _
  have hC : B * B ^ 2 ≤ C := le_max_right _ _
  refine ⟨s,c,C,hc,hB.trans_le hBC,?_⟩
  filter_upwards [hs] with x hx
  obtain ⟨y,hy,hry,hU,hsrc,hl,hu,hg,hθ⟩ := hx
  have hunit (v : E) (hv : (lengths y).size (p x) v ≤ 1) : ‖v‖ ≤ B :=
    (hU v hv).trans hry
  refine ⟨y,hy,hsrc,hl,hu.trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)),?_,?_⟩
  · intro v hv
    have hop := (G E (P.metric A R) σ y (p x)).le_opNorm v
    refine (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul hg (pow_le_pow_left₀ (norm_nonneg _) (hunit v hv) 2)
      (sq_nonneg _) (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  · intro v hv
    have hop := (T E (P.metric A R) σ y (p x)).le_opNorm v
    rw [Fin.prod_univ_two] at hop
    have hprod : ‖v 0‖ * ‖v 1‖ ≤ B ^ 2 := by
      rw [sq]
      exact mul_le_mul (hunit _ (hv 0)) (hunit _ (hv 1)) (norm_nonneg _) hB.le
    have hn := (Metric.radius_pos h σ p hne x).le
    refine hop.trans ((mul_le_mul hθ hprod (by positivity) (by positivity)).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hC (by positivity)

end DivisorNeighborhoods.Gluing.Presentation
