module

public import Bridges.LeviRank
public import Bridges.MetricMass

/-!
# Lemma 4.2 for the actual Kähler volume

One choice of an extension at a single high order gives the estimates
for every admissible truncation. Both the integral and the pointwise
exterior product are zero. Pointwise vanishing uses continuity and
positivity of the measure on open sets.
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



omit [Measure.IsOpenPosMeasure ν] in
theorem band_estimates (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (r : Region σ p K) (P : Presentation D L h σ)
    (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hf : Regular E p Φ) (hcont : ContinuousOn Φ (K \ {y | σ y = 0}))
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β)
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (ext : Extension τ (Ideals.orderFor m μ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (ho : OuterBound σ p K Φ c₀) :
    Growth.HasEstimates ν (spectrum k b hf c₀) μ β := by
  have : IsManifold 𝓘(ℝ,E) ∞ M := real_manifold E M
  obtain ⟨a⟩ := adapted_of_extension D hc hY ext
  obtain ⟨R⟩ := exists_partition hY a
  let g := P.metric a R
  have hlog : Regular E p (potential g σ) :=
    fun x => P.smooth_log a R (hw x) (mem_chart_source E _) (r.nonzero x)
  have hs : SmallMetric k g h σ p μ := by
    obtain ⟨S,_,B,_,hB,hw'⟩ := P.reference_bounds_unit a R hY r.closure_compact
      r.inside r.nonzero (fun y => k.length y.val)
    refine ⟨B,hB,?_⟩
    filter_upwards [hw'] with x hx
    obtain ⟨y,_,hy,_,_,hd,hθ⟩ := hx
    exact ⟨y,hy,hd,hθ⟩
  have hoff : 0 ≤ Cutoff.offset c₀ := hc₀.le.trans (Cutoff.offset_bounds c₀).1
  obtain ⟨_,hu,hO⟩ := Growth.affine_tail hoff ht (Cutoff.comp_affine c₀ ht) hg
  refine band_estimates_of_cut model hn r hσ hlog hs (hf.comp (Cutoff.smooth_truncate c₀))
    (fun x => (hf x).truncate_pos (hp x) c₀) ?_ hu hb hO
  filter_upwards [r.common_cut hσ hcont ho ht g] with s hcut
  obtain ⟨S,hS,hi,hout⟩ := hcut
  refine ⟨S,hS,?_,hout⟩
  intro x hx hs'
  exact (hf x).truncate_off (lt_of_not_ge fun ht' => hx (hi x ht' hs'))

/-- Nonnegative density of (ddᶜu)² ∧ ω^(n−2) relative to ωⁿ/n!. -/
def Model.bulkDensity (model : Model C p ν k b) (Φ : M → ℝ) (c₀ : ℝ) : X → ℝ≥0∞ :=
  model.squareDensity (Cutoff.truncate c₀ ∘ Φ)

omit [Measure.IsOpenPosMeasure ν] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] in
theorem Model.bulkDensity_eq (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (hf : Regular E p Φ) (c₀ : ℝ) :
    model.bulkDensity Φ c₀ = Growth.density ∘ spectrum k b hf c₀ :=
  funext fun x => congrArg ENNReal.ofReal (model.mass hn hf c₀ x)

omit [Measure.IsOpenPosMeasure ν] in
theorem lemma_4_2 (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (r : Region σ p K) (P : Presentation D L h σ)
    (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hf : Regular E p Φ) (hcont : ContinuousOn Φ (K \ {y | σ y = 0}))
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β)
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (ext : Extension τ (Ideals.orderFor m μ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (ho : OuterBound σ p K Φ c₀)
    (hμ : β + 1 < (μ : ℝ)) :
    (∫⁻ x, model.bulkDensity Φ c₀ x ∂ν) = 0 := by
  obtain ⟨ψ,χ,hψ,hχ,hbnd⟩ := band_estimates model hn r P τ hY hc hw hσ hf hcont hp ht hb hg ext hc₀ ho
  rw [model.bulkDensity_eq hn hf c₀]
  exact Mass.mass_zero (model.continuous_density hn hf c₀).measurable hψ hχ hμ hbnd

/-- The actual top form vanishes, and the truncated potential has
complex Levi rank at most one even inside the transition region. -/
theorem wedge_zero_rank_le_one (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (r : Region σ p K) (P : Presentation D L h σ)
    (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hf : Regular E p Φ) (hcont : ContinuousOn Φ (K \ {y | σ y = 0}))
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β)
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (ext : Extension τ (Ideals.orderFor m μ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (ho : OuterBound σ p K Φ c₀)
    (hμ : β + 1 < (μ : ℝ)) (x : X) :
    let a := levi E (Cutoff.truncate c₀ ∘ Φ) (p x)
    (put a * (put a * put (k.coeff (p x) (p x)) ^ (Fintype.card ι - 2)) = 0) ∧
    ((hf x).comp (Cutoff.smooth_truncate c₀)).leviRank ≤ 1 := by
  have hm := lemma_4_2 model hn r P τ hY hc hw hσ hf hcont hp ht hb hg ext hc₀ ho hμ
  rw [model.bulkDensity_eq hn hf c₀] at hm
  have hd := model.continuous_density hn hf c₀
  have he := (lintegral_eq_zero_iff hd.measurable).mp hm
  have hz : Growth.density (spectrum k b hf c₀ x) = 0 :=
    congrFun (Measure.eq_of_ae_eq he hd continuous_const) x
  have hpos := spectrum_nonneg k b hf c₀ hp x
  have hh : 0 ≤ wFactor ι * Trace.wedgeCoefficient (spectrum k b hf c₀ x) :=
    mul_nonneg (by unfold wFactor; positivity) (pair_nonneg hpos hpos)
  have hval : wFactor ι * Trace.wedgeCoefficient (spectrum k b hf c₀ x) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hz) hh
  constructor
  · rw [← k.frame_spec b (p x),square_top (k.frame b (p x)) hn ((hf x).truncate_real c₀)]
    change ((wFactor ι * Trace.wedgeCoefficient (spectrum k b hf c₀ x) : ℝ) : ℂ) • _ = 0
    rw [hval,Complex.ofReal_zero,zero_smul]
  · have heq : Growth.leviRank (spectrum k b hf c₀ x) =
        ((hf x).comp (Cutoff.smooth_truncate c₀)).leviRank :=
      (((hf x).truncate_real c₀).rank (k.frame b (p x))).trans
        (((hf x).truncate_real c₀).matrix_rank _)
    rw [← heq]
    exact Growth.rank_le_one_of_zero hpos hz

end DivisorNeighborhoods.Kahler
