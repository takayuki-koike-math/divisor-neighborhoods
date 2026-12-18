module

public import Bridges.MetricLemma

/-!
# The local differential forms and the estimates used in Lemma 4.2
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
/-- The chart estimates follow from the local identities. Compactness simultaneously bounds the chart sizes of unit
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

end DivisorNeighborhoods.Reduction
