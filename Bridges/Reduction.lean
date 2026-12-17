module

public import Bridges.MetricLemma

/-!
# From a single jet to a failed extension (v7, Theorem 1.3(1))

The metric, partition of unity, level-independent constants and estimates
are constructed. The remaining differential-form inputs consist of the
realization in charts, compact supports, the cutoff rules and pointwise
identities in two unitary frames. No estimate on their coordinates is
required. The charts and the unitary frames need not vary smoothly together.
-/

@[expose] public section
noncomputable section
open Set Filter Bundle MeasureTheory Asymptotics ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ENNReal
namespace DivisorNeighborhoods.Reduction
open Gluing Assembly Coefficients
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
  {m μ : ℕ}

variable {X F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {n : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model n) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {A : Type} {c : A → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model n)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {σ : ∀ y, V y} {p : X → M} {ν : Measure X} [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    {h : ContinuousMetric F V} {K : Set M} {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : X → ι → ℝ} {b c₀ : ℝ} {Φ : X → ℝ}

/-- The residual geometric input for a *specified* metric g.
The lengths are those of tangent vectors in the background metric ω.
Only their values on the chart neighborhoods are relevant. -/
structure LocalForms
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M]
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (σ : ∀ y, V y) (p : X → M) (ν : Measure X) (u : X → ℝ)
    (H : X → ι → ℝ) (g : ContinuousMetric F V) (χ : ℝ → ℝ)
    (l : ∀ y : {y | σ y = 0}, Length E y.val) where
  B : Type
  [ringB : Ring B]
  calcData : Forms.Calculus B
  realization : Atlas.Representation calcData C
  volume : Transfer.Volume realization.integration ν u
  U : {y | σ y = 0} → Set M
  near : ∀ y, U y ∈ 𝓝 y.val
  levels : ∀ᶠ s in atTop, ∃ q : Transfer.Level volume (Metric.logWeight g σ p) χ s,
    Evaluation q ∧ (∀ x, q.bulk x = wFactor ι * Trace.wedgeCoefficient (H x)) ∧
    ∀ x ∈ Mass.band (Metric.logWeight g σ p) s, ∀ y : {y | σ y = 0},
      p x ∈ U y → p x ∈ (chartAt E y.val).source →
      Nonempty (UnitAxes q x (H x) (T E g σ y (p x)) (G E g σ y (p x)) ((l y).size (p x)))

variable [FiniteDimensional ℂ E]
    {D : Jet.DivisorData (E := E) {y | σ y = 0} m}
    {l : ∀ y : {y | σ y = 0}, Length E y.val}

omit [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [VectorBundle ℂ F V] [OpensMeasurableSpace X] [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν] in
/-- The interface used in the previous proof now follows from the local
identities. Compactness simultaneously bounds the chart sizes of unit
vectors and the analytic constants on every sufficiently high band. -/
theorem chart_estimates
    (P : Presentation D L h σ) (a : Adapted L D (2 * μ + 1)) (R : Partition a)
    (hY : IsCompact {y | σ y = 0}) (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hne : ∀ x, σ (p x) ≠ 0) (hpos : ∀ x i, 0 ≤ H x i)
    {χ : ℝ → ℝ} (hχ : Mass.Cutoff χ) (hs : ContDiff ℝ ∞ χ)
    {u : X → ℝ} (data : LocalForms E C σ p ν u H (P.metric a R) χ l) :
    Nonempty (ChartEstimates (F := F) C σ p ν u H μ) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let := data.ringB
  let g := P.metric a R
  choose r _hr hb using fun y => (l y).bound
  let U := fun y => data.U y ∩ {z : M | ∀ v, (l y).size z v ≤ 1 → ‖v‖ ≤ r y}
  have hu : ∀ y, U y ∈ 𝓝 y.val := fun y => inter_mem (data.near y) (hb y)
  obtain ⟨S,B,hB,hev⟩ := P.uniform a R hY (fun y => y.property) U hu r
  let good := {z : M | ∃ y ∈ S, r y ≤ B ∧ z ∈ U y ∧ ChartBound E g σ μ y z B}
  have hg : p ⁻¹' good ∈ Metric.nearZeros σ p := Filter.mem_comap.mpr ⟨good,hev,Subset.rfl⟩
  have ht := Metric.band_approach g σ p hK hpK hσ _ hg
  have hlevels : ∀ᶠ s : ℝ in atTop, ∃ q : Transfer.Level data.volume
      (Metric.logWeight g σ p) χ s, Evaluation q ∧
      (∀ x, q.bulk x = wFactor ι * Trace.wedgeCoefficient (H x)) ∧
      ∀ x ∈ Mass.band (Metric.logWeight g σ p) s, ∃ (θ : E [⋀^Fin 2]→L[ℝ] ℂ) (d : E →L[ℝ] ℝ),
        ‖θ‖ ≤ B * Real.exp (-(μ : ℝ) * s) ∧ ‖d‖ ^ 2 ≤ B * Real.exp s ∧
        Nonempty (Axes q x (H x) θ d B) := by
    filter_upwards [ht,data.levels] with s hband hdata
    obtain ⟨q,e,hq,axes⟩ := hdata
    refine ⟨q,e,hq,fun x hx => ?_⟩
    obtain ⟨y,_,hy,⟨hU,hd⟩,hsrc,hbnd⟩ := hband hx
    obtain ⟨ax⟩ := axes x hx y hU hsrc
    obtain ⟨hd',hθ⟩ := hbnd s (hne x) hx
    exact ⟨_,_,hθ,hd',⟨ax.axes (fun v hv => (hd v hv).trans hy)⟩⟩
  obtain ⟨b,hb',bounds⟩ := levels_of_axes hχ hs hB (Nat.cast_nonneg _) hpos hlevels
  exact ⟨⟨g,data.B,data.calcData,data.realization,data.volume,χ,hχ,b,hb',bounds⟩⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- The single-order obstruction with the metric and all estimates
constructed from the finite jet and the remaining form identities. -/
theorem obstruction (P : Presentation D L h σ)
    (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V))) (hp : Continuous p)
    (hne : ∀ x, σ (p x) ≠ 0)
    (hb : 0 < b) (hμ : b + 1 < (μ : ℝ)) (hc₀ : 0 < c₀)
    (ht : Tendsto Φ (Metric.nearZeros σ p) atTop)
    (hg : Φ =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) b)
    (hpos : ∀ x i, 0 ≤ H x i) (hd : Continuous (Growth.density ∘ H))
    (hr : ∃ x, 1 < Growth.leviRank (H x))
    (forms : ∀ (a : Adapted L D (2 * μ + 1)) (R : Partition a),
      Nonempty (LocalForms E C σ p ν (Cutoff.truncate c₀ ∘ Φ) H (P.metric a R)
        Real.smoothTransition l)) :
    IsEmpty (Extension τ (Ideals.orderFor m μ)) := by
  apply Assembly.obstruction D τ hY hc hK hpK hσ hp hne hb hμ hc₀ ht hg hpos hd hr (C := C) (ν := ν)
  intro a
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : IsManifold 𝓘(ℝ,E) ∞ M := real_manifold E M
  obtain ⟨R⟩ := exists_partition hY a
  obtain ⟨f⟩ := forms a R
  have hχ : Mass.Cutoff Real.smoothTransition :=
    ⟨Real.smoothTransition.monotone,
     fun _ ht => Real.smoothTransition.zero_of_nonpos (by linarith),
     fun _ ht => Real.smoothTransition.one_of_one_le ht⟩
  exact chart_estimates P a R hY hK hpK hσ hne hpos hχ Real.smoothTransition.contDiff f

/-- Version 7 uses only a one-sided bound, since Φ diverges to +∞.
The Levi rank condition is needed where the truncation is affine. -/
theorem finite_type [(Metric.nearZeros σ p).NeBot] (P : Presentation D L h σ)
    (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V))) (hp : Continuous p)
    (hne : ∀ x, σ (p x) ≠ 0)
    (hb : 0 < b) (hc₀ : 0 < c₀)
    (ht : Tendsto Φ (Metric.nearZeros σ p) atTop)
    (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in Metric.nearZeros σ p,
      Φ x ≤ B * Metric.radius h σ p x ^ (-b))
    (hpos : ∀ x i, 0 ≤ H x i) (hd : Continuous (Growth.density ∘ H))
    (hr : ∀ x, c₀ + 1 < Φ x → 1 < Growth.leviRank (H x))
    (forms : ∀ μ : ℕ, b + 1 < (μ : ℝ) → ∀ (a : Adapted L D (2 * μ + 1)) (R : Partition a),
      Nonempty (LocalForms E C σ p ν (Cutoff.truncate c₀ ∘ Φ) H (P.metric a R)
        Real.smoothTransition l)) :
    ∃ k : ℕ, 1 ≤ k ∧ IsEmpty (Extension τ k) := by
  obtain ⟨μ, hμ⟩ := exists_nat_gt (b + 1)
  have hμ' : 0 < μ := by exact_mod_cast (show (0 : ℝ) < μ by linarith)
  have hk : 1 ≤ Ideals.orderFor m μ := by
    have hmul := Nat.mul_le_mul_right (2 * μ + 1) (show 1 ≤ m from D.positive)
    rw [one_mul] at hmul
    unfold Ideals.orderFor
    omega
  obtain ⟨x,hx⟩ := (ht.eventually (eventually_gt_atTop (c₀ + 1))).exists
  refine ⟨_,hk,obstruction P τ hY hc hK hpK hσ hp hne hb hμ hc₀ ht ?_ hpos hd
    ⟨x,hr x hx⟩ (forms μ hμ)⟩
  obtain ⟨B,_,hB⟩ := hg
  refine isBigO_iff.mpr ⟨B,?_⟩
  filter_upwards [hB, ht.eventually (eventually_ge_atTop 0)] with z hz hz'
  have hpw := Real.rpow_pos_of_pos (Metric.radius_pos h σ p hne z) (-b)
  rw [Real.norm_of_nonneg hz', Order.power, Real.norm_of_nonneg hpw.le]
  exact hz

end DivisorNeighborhoods.Reduction
