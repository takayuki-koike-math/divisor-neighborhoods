module

public import ANNS.ChapterI.CompactHermitianComparison
public import DivisorNeighborhoods.Obstruction

/-!
# Hermitian norms and growth near a divisor

This bridge uses ANNS's compact comparison for continuous Hermitian metrics
on an actual vector bundle. Take `M` to be a neighborhood of the compact
closure of `U`, `K` that closure, and `p : X → M` the inclusion of `U ∖ Y`.
The section `σ` represents the canonical section and its zero set represents
the support of the divisor. No smoothness of that zero set is required.

We deduce the norm comparison in (4.5), invariance of the set of exponents
in Theorem 1.3(2), and uniform approach of the bands to the zero set. The
last result constructs the metric input of the mass argument from form
data. The curvature estimates and the construction of the high-order
metric remain separate geometric inputs.
-/

@[expose] public section
noncomputable section

open ANNS.HermitianMetric Asymptotics Bundle Filter MeasureTheory Set
open scoped Topology

namespace DivisorNeighborhoods.Metric

variable {M X F : Type*} {E : M → Type*}
  [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℂ (E y)]
  [TopologicalSpace (TotalSpace F E)]

/-- Section norm on the punctured neighborhood, pulled back by `p`. -/
def radius (g : ContinuousMetric F E) (σ : ∀ y, E y) (p : X → M) (x : X) : ℝ :=
  g.metricNorm (p x) (σ (p x))

/-- The logarithmic potential `ψ_μ` in Lemma 4.1. Only evaluated off the zeros. -/
def logWeight (g : ContinuousMetric F E) (σ : ∀ y, E y) (p : X → M) (x : X) : ℝ :=
  -Real.log (radius g σ p x ^ 2)

variable (g h : ContinuousMetric F E) (σ : ∀ y, E y) (p : X → M)

theorem radius_pos (hne : ∀ x, σ (p x) ≠ 0) (x : X) :
    0 < radius g σ p x := g.metricNorm_pos _ _ (hne x)

theorem exp_neg_logWeight (hne : ∀ x, σ (p x) ≠ 0) (x : X) :
    Real.exp (-logWeight g σ p x) = radius g σ p x ^ 2 := by
  rw [logWeight, neg_neg, Real.exp_log (pow_pos (radius_pos g σ p hne x) _)]

variable [TopologicalSpace M] {K : Set M}

/-- Approach to the zero set in the ambient space, viewed on the punctured
domain. In particular the outer boundary is not part of the limiting set. -/
def nearZeros (σ : ∀ y, E y) (p : X → M) : Filter X :=
  Filter.comap p (𝓝ˢ {y | σ y = 0})

/-- The norm tends to zero from the right along the punctured neighborhood. -/
theorem tendsto_radius (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F E)))
    (hne : ∀ x, σ (p x) ≠ 0) :
    Tendsto (radius g σ p) (nearZeros σ p) (𝓝[>] 0) := by
  have hc : Continuous (fun y => g.metricNorm y (σ y)) :=
    g.metricNorm_continuous.comp hσ
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (radius_pos g σ p hne)⟩
  intro T hT
  change (radius g σ p) ⁻¹' T ∈ nearZeros σ p
  refine Filter.mem_comap.mpr ⟨(fun y => g.metricNorm y (σ y)) ⁻¹' T,
    mem_nhdsSet_iff_forall.mpr ?_, Subset.rfl⟩
  intro y hy
  apply hc.continuousAt
  simpa only [show σ y = 0 from hy, g.metricNorm_zero] using hT

/-- The weight is continuous wherever the canonical section is nonzero. -/
theorem continuous_logWeight [TopologicalSpace X]
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F E)))
    (hp : Continuous p) (hne : ∀ x, σ (p x) ≠ 0) :
    Continuous (logWeight g σ p) := by
  have hc : Continuous (radius g σ p) := (g.metricNorm_continuous.comp hσ).comp hp
  exact ((hc.pow 2).log fun x => (pow_pos (radius_pos g σ p hne x) 2).ne').neg

/-- v7, before (4.11). Outside any open neighborhood of the zero set, the
logarithmic weight is bounded above on the remaining compact set. Therefore
every band of width three eventually lies inside that neighborhood. -/
theorem band_approach (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F E))) :
    ∀ S ∈ nearZeros σ p, ∀ᶠ t in atTop, Mass.band (logWeight g σ p) t ⊆ S := by
  intro S hS
  obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS
  obtain ⟨V, hV, hZ, hVT⟩ := mem_nhdsSet_iff_exists.mp hT
  have hc : Continuous (fun y => g.metricNorm y (σ y)) :=
    g.metricNorm_continuous.comp hσ
  have hψ : ContinuousOn (fun y => -Real.log (g.metricNorm y (σ y) ^ 2)) (K \ V) := by
    apply ContinuousOn.neg
    apply (hc.pow 2).continuousOn.log
    intro y hy
    exact (pow_pos (g.metricNorm_pos y _ (fun he => hy.2 (hZ he))) 2).ne'
  obtain ⟨B, hB⟩ := (hK.diff hV).bddAbove_image hψ
  filter_upwards [eventually_gt_atTop (B + 3)] with t ht
  intro x hx
  apply hTS
  apply hVT
  by_contra h
  have hle : logWeight g σ p x ≤ B := hB ⟨p x, ⟨hpK x, h⟩, rfl⟩
  have hlow : -3 ≤ logWeight g σ p x - t := (abs_le.mp hx).1
  linarith

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [FiberBundle F E] [VectorBundle ℂ F E]

/-- ANNS's uniform equivalence applied fiberwise to the canonical section. -/
theorem radius_bounds (hK : IsCompact K) (hpK : ∀ x, p x ∈ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x,
      c * radius h σ p x ≤ radius g σ p x ∧ radius g σ p x ≤ C * radius h σ p x := by
  obtain ⟨C, d, hC, hd, bounds⟩ := g.metricNorm_compact_equivalent h hK
  refine ⟨d⁻¹, C, inv_pos.mpr hd, hC, fun x => ?_⟩
  obtain ⟨hgh, hhg⟩ := bounds (p x) (hpK x) (σ (p x))
  exact ⟨(inv_mul_le_iff₀ hd).mpr hhg, hgh⟩

/-- The first line of (4.5), using the order-`μ` metric `g` and reference
metric `h`. Squaring the comparison preserves its direction by nonnegativity. -/
theorem squared_comparison (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hne : ∀ x, σ (p x) ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x,
      c * radius h σ p x ^ 2 ≤ Real.exp (-logWeight g σ p x) ∧
      Real.exp (-logWeight g σ p x) ≤ C * radius h σ p x ^ 2 := by
  obtain ⟨c, C, hc, hC, hb⟩ := radius_bounds g h σ p hK hpK
  refine ⟨c ^ 2, C ^ 2, pow_pos hc _, pow_pos hC _, fun x => ?_⟩
  rw [exp_neg_logWeight g σ p hne, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (mul_pos hc (radius_pos h σ p hne x)).le (hb x).1 _,
    pow_le_pow_left₀ (radius_pos g σ p hne x).le (hb x).2 _⟩

/-- v7, lines 335–337. The power bound on an individual function does not
depend on which continuous Hermitian metric defines the reference radius. -/
theorem power_growth_iff (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hne : ∀ x, σ (p x) ≠ 0) (l : Filter X) (u : X → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    u =O[l] Order.power (radius g σ p) b ↔ u =O[l] Order.power (radius h σ p) b := by
  obtain ⟨c, C, hc, hC, bounds⟩ := radius_bounds g h σ p hK hpK
  constructor
  · exact fun hu => hu.trans (Order.power_isBigO_of_bound hb
      (Eventually.of_forall (radius_pos h σ p hne))
      ⟨c, hc, Eventually.of_forall fun x => (bounds x).1⟩)
  · exact fun hu => hu.trans (Order.power_isBigO_of_bound hb
      (Eventually.of_forall (radius_pos g σ p hne))
      ⟨C⁻¹, inv_pos.mpr hC, Eventually.of_forall fun x => (inv_mul_le_iff₀ hC).mpr (bounds x).2⟩)

/-- Changing the reference Hermitian metric preserves the
whole set of admissible growth exponents, including the empty case. -/
theorem exponents_eq (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hne : ∀ x, σ (p x) ≠ 0) (l : Filter X) (Strict : (X → ℝ) → Prop) :
    Order.exponents l (radius g σ p) Strict = Order.exponents l (radius h σ p) Strict := by
  obtain ⟨c, C, hc, hC, hb⟩ := radius_bounds g h σ p hK hpK
  exact Order.exponents_eq_of_comparable Strict
    (Eventually.of_forall (radius_pos g σ p hne))
    (Eventually.of_forall (radius_pos h σ p hne))
    ⟨c, hc, Eventually.of_forall fun x => (hb x).1⟩
    ⟨C⁻¹, inv_pos.mpr hC, Eventually.of_forall fun x => (inv_mul_le_iff₀ hC).mpr (hb x).2⟩

/-- v7, after (4.16). The bound near the zeros in the reference metric `h`
gives a uniform exponential bound on every sufficiently high band of `g`. -/
theorem band_growth (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F E))) (hne : ∀ x, σ (p x) ≠ 0)
    {u : X → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hu : u =O[nearZeros σ p] Order.power (radius h σ p) b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in atTop,
      ∀ x ∈ Mass.band (logWeight g σ p) t, |u x| ≤ D * Real.exp (b * t / 2) := by
  obtain ⟨_, a, _, ha, hcomp⟩ := squared_comparison g h σ p hK hpK hne
  obtain ⟨B, hB, hbig⟩ := hu.exists_pos
  refine ⟨B * (Real.exp (-3) / a) ^ (-b / 2), by positivity, ?_⟩
  filter_upwards [band_approach g σ p hK hpK hσ _ hbig.bound] with t ht
  intro x hx
  have hr := (radius_pos h σ p hne x).le
  apply Mass.band_growth hr ha hB.le hb hx (hcomp x).2
  simpa only [mem_ofPred_eq, Order.power, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr (-b))]
    using ht hx

section Forms

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} {u : X → ℝ} {χ : ℝ → ℝ} {μ : ℕ} {C : ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {L : X → ι → ℝ}
  {A : Type*} [Ring A] {D : Forms.Calculus A} {I : Forms.Integration D}

/-- Supply the geometric norm comparison, measurability and band approach to
the existing form-based constructor. The only estimates still supplied by
the caller are the pointwise bounds on the forms in `Transfer.Level.Bounds`. -/
theorem metricInput_of_forms (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F E)))
    (hp : Continuous p) (hne : ∀ x, σ (p x) ≠ 0)
    (v : Transfer.Volume I ν u) (hχ : Mass.Cutoff χ) (hC : 0 ≤ C)
    (hlevels : ∀ᶠ t in atTop, ∃ q : Transfer.Level v (logWeight g σ p) χ t,
      q.Bounds (Growth.density ∘ L) C μ) :
    Nonempty (Growth.MetricInput ν (nearZeros σ p) (radius h σ p) u L μ) := by
  obtain ⟨_, a, _, ha, hcomp⟩ := squared_comparison g h σ p hK hpK hne
  exact ⟨Growth.MetricInput.of_forms v (continuous_logWeight g σ p hσ hp hne).measurable
    hχ ha hC (band_approach g σ p hK hpK hσ)
    (Eventually.of_forall fun x => ⟨(radius_pos h σ p hne x).le, (hcomp x).2⟩) hlevels⟩

end Forms
end DivisorNeighborhoods.Metric
