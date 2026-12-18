module

public import Bridges.BandRealization

/-!
# The actual compact bands and the reference radius

Translate the local estimates to (4.11) and control the height on
large levels. Only the sign of the function near the zero set enters
the estimates.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Forms Transfer Coefficients MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal


open Bundle ANNS.HermitianMetric ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral
variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X]
    {p : X → M} {ν : Measure X} {u : M → ℝ} {χ : ℝ → ℝ}
    [IsManifold 𝓘(ℂ,H n) ∞ M]
    {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {g : ContinuousMetric F V}
    [T2Space M] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {h : ContinuousMetric F V} {K : Set M} {μ : ℕ}

variable {β : ℝ}

/-- The two-sided estimate on the band and compactness in the punctured
domain, without assuming a nonempty band. -/
def RadiusBands (ψ r : X → ℝ) : Prop :=
  (∀ᶠ s in atTop, IsCompact (Mass.band ψ s)) ∧
  ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ s, ∀ x ∈ Mass.band ψ s,
    a * Real.exp (-s) ≤ r x ^ 2 ∧ r x ^ 2 ≤ d * Real.exp (-s)

omit [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ M]
  [T2Space M] in
theorem radius_bands (g h : ContinuousMetric F V) (r : Region σ p K)
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hc : ∀ᶠ s in atTop, ∃ S : Set X, IsCompact S ∧ Mass.band (Metric.logWeight g σ p) s ⊆ S) :
    RadiusBands (Metric.logWeight g σ p) (Metric.radius h σ p) := by
  obtain ⟨a,d,ha,hd,he⟩ := Metric.squared_comparison g h σ p r.closure_compact r.inside r.nonzero
  have hcont := Metric.continuous_logWeight g σ p hσ r.embedding.continuous r.nonzero
  constructor
  · filter_upwards [hc] with s hs
    obtain ⟨S,hS,hi⟩ := hs
    exact hS.of_isClosed_subset (isClosed_le (hcont.sub continuous_const).abs continuous_const) hi
  refine ⟨Real.exp (-3) / d,a⁻¹ * Real.exp 3,by positivity,by positivity,?_⟩
  intro s x hx
  exact ⟨Mass.band_radius_lower hd hx (he x).2,by
    simpa using (powers_on_band 1 ha hd (he x).1 (he x).2 hx).2⟩

omit [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ M]
  [T2Space M] in
theorem radius_height (g : ContinuousMetric F V) (r : Region σ p K)
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hb : 0 ≤ β) (hg : ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in Metric.nearZeros σ p,
      0 ≤ u (p x) ∧ u (p x) ≤ L * Metric.radius h σ p x ^ (-β)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ x ∈ Mass.band (potential g σ ∘ p) s,
      0 ≤ (u ∘ p) x ∧ (u ∘ p) x ≤ B * Real.exp (β * s / 2) := by
  obtain ⟨_,a,_,ha,he⟩ := Metric.squared_comparison g h σ p r.closure_compact r.inside r.nonzero
  obtain ⟨L,hL,hu⟩ := hg
  refine ⟨L * (Real.exp (-3) / a) ^ (-β / 2),by positivity,?_⟩
  filter_upwards [Metric.band_approach g σ p r.closure_compact r.inside hσ _ hu] with s hs
  intro x hx
  have hv := hs hx
  exact ⟨hv.1,Mass.band_growth (Metric.radius_pos h σ p r.nonzero x).le ha hL.le hb
    hx (he x).2 hv.2⟩

variable [BorelSpace X]

theorem uniform_of_volume (Ω : Kahler.Form (H n) M) (hn : 2 ≤ n)
    (hv : Ω.IsVolume p ν) (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hf : Regular (H n) p (potential g σ)) (hs : SmallMetric Ω.toBackground g h σ p μ)
    (hu : Regular (H n) p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi (H n) u (p x)) v)
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi (H n) u (p x) = 0)
    (hb : 0 ≤ β) (hg : ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in Metric.nearZeros σ p,
      0 ≤ u (p x) ∧ u (p x) ≤ L * Metric.radius h σ p x ^ (-β)) :
    let f := potential g σ
    RadiusBands (f ∘ p) (Metric.radius h σ p) ∧
    ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → Mass.Cutoff χ →
      HasLocalForms Ω p ν u g σ χ ∧
      UniformBands ν (u ∘ p) (f ∘ p) χ μ β (matrixField Ω.toBackground p)
        (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  have : IsFiniteMeasure ν := hv.1
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  intro f
  have hcut := r.levi_cut hY hσ hl g
  constructor
  · refine radius_bands g h r hσ ?_
    filter_upwards [hcut] with s hh
    obtain ⟨S,hS,_,hi⟩ := hh
    exact ⟨S,hS,hi⟩
  intro χ hc hχ
  obtain ⟨h₁,h₂⟩ := bands_of_volume Ω hn hv r hY hσ hf hs hu hp hl hc hχ
  have hψ := (Metric.continuous_logWeight g σ p hσ r.embedding.continuous r.nonzero).measurable
  obtain ⟨_,hB,hg'⟩ := radius_height g r hσ hb hg
  exact ⟨h₁,h₂.uniform hψ hb hB hg'⟩

end DivisorNeighborhoods.Lecture
