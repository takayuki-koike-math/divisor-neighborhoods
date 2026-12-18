module

public import Bridges.SmallMetric
public import Bridges.OuterSupport
public import Bridges.FunctionForms

/-!
# The mass estimate for a given small-curvature metric

No jets, flat structure, or divergence of u at Y are required here.
The logarithmic weight only needs to be smooth on the puncture.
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

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
    [OpensMeasurableSpace X] [IsFiniteMeasure ν]
    {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {σ : ∀ y, V y} {h g : ContinuousMetric F V} {K : Set M} {u : M → ℝ}
    {μ : ℕ} {β : ℝ}
open Asymptotics

omit [T2Space M] in
theorem band_estimates_of_cut (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (r : Region σ p K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hlog : Regular E p (potential g σ)) (hs : SmallMetric k g h σ p μ)
    (hu : Regular E p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hcut : ∀ᶠ s in atTop, ∃ S : Set X, IsCompact S ∧
      (∀ x, x ∉ S → Metric.logWeight g σ p x ≤ s + 1 → levi E u (p x) = 0) ∧
      Mass.band (Metric.logWeight g σ p) s ⊆ S)
    (h₀ : ∀ᶠ x in Metric.nearZeros σ p, 0 ≤ u (p x)) (hb : 0 < β)
    (hg : (u ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β) :
    Growth.HasEstimates ν (leviSpectrum k b hu) μ β := by
  have hχ : Mass.Cutoff Real.smoothTransition :=
    ⟨Real.smoothTransition.monotone,
     fun _ ht => Real.smoothTransition.zero_of_nonpos (by linarith),
     fun _ ht => Real.smoothTransition.one_of_one_le ht⟩
  obtain ⟨d,he⟩ := model.localForms_of_vanish hn hu hcut
    (fun x _ hy => (hlog x).overlap hy) Real.smoothTransition.contDiff hχ
  let := d.ringB
  obtain ⟨L,hL,hband⟩ := hs.band r.closure_compact r.inside hσ r.nonzero
  have hpos (x : X) (i : ι) : 0 ≤ leviSpectrum k b hu x i :=
    (hu x).real.values_nonneg _ (hp x) i
  have hlv : ∀ᶠ s in atTop, ∃ q : Level d.volume (Metric.logWeight g σ p) Real.smoothTransition s,
      Evaluation q ∧ (∀ x, q.bulk x = wFactor ι * Trace.wedgeCoefficient (leviSpectrum k b hu x)) ∧
      ∀ x ∈ Mass.band (Metric.logWeight g σ p) s, ∃ T G : ℝ, 0 ≤ T ∧ 0 ≤ G ∧
        T ≤ L * Real.exp (-(μ : ℝ) * s) ∧ G ≤ L * Real.exp s ∧
        Nonempty (Coefficients.Frame q x (leviSpectrum k b hu x) T G) := by
    filter_upwards [hband,d.levels] with s hb' hd
    obtain ⟨q,hq,hW,hax⟩ := hd
    refine ⟨q,hq,hW,?_⟩
    intro x hx
    obtain ⟨y,hy,hh⟩ := hb' x hx
    obtain ⟨ax⟩ := hax x hx y (by rw [he]; exact mem_univ _) hy
    exact ⟨_,_,mul_nonneg hL (Real.exp_pos _).le,mul_nonneg hL (Real.exp_pos _).le,
      le_rfl,le_rfl,⟨frame_of_units ax hh⟩⟩
  obtain ⟨a,ha,levels⟩ := levels_of_frames hχ Real.smoothTransition.contDiff hL
    (Nat.cast_nonneg _) hpos hlv
  obtain ⟨mi⟩ := Metric.metricInput_of_forms g h σ p r.closure_compact r.inside
    hσ r.embedding.continuous r.nonzero d.volume hχ ha levels
  exact mi.estimates hb h₀ hg

theorem band_estimates_of_small (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hlog : Regular E p (potential g σ)) (hs : SmallMetric k g h σ p μ)
    (hu : Regular E p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi E u (p x) = 0)
    (h₀ : ∀ᶠ x in Metric.nearZeros σ p, 0 ≤ u (p x)) (hb : 0 < β)
    (hg : (u ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β) :
    Growth.HasEstimates ν (leviSpectrum k b hu) μ β := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact band_estimates_of_cut model hn r hσ hlog hs hu hp (r.levi_cut hY hσ hl g) h₀ hb hg

/-- Real top coefficient relative to the Kähler volume, taken in ℝ≥0∞
so no integrability is presupposed in the initial Stokes argument. -/
def Model.squareDensity (model : Model C p ν k b) (u : M → ℝ) : X → ℝ≥0∞ :=
  let t := model.D.ddc (model.lift u)
  ENNReal.ofReal ∘ model.coeff (t * (t * model.Ω ^ (Fintype.card ι - 2)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] in
theorem Model.squareDensity_eq (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (hu : Regular E p u) :
    model.squareDensity u = Growth.density ∘ leviSpectrum k b hu :=
  funext fun x => congrArg ENNReal.ofReal (model.mass_of_regular hn hu x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
    [OpensMeasurableSpace X] [IsFiniteMeasure ν] [DecidableEq ι] in
theorem Model.continuous_squareDensity (model : Model C p ν k b) (u : M → ℝ) :
    Continuous (model.squareDensity u) :=
  ENNReal.continuous_ofReal.comp (model.continuous _)

theorem mass_zero_of_small (model : Model C p ν k b) (hn : 2 ≤ Fintype.card ι)
    (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hlog : Regular E p (potential g σ)) (hs : SmallMetric k g h σ p μ)
    (hu : Regular E p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi E u (p x) = 0)
    (h₀ : ∀ᶠ x in Metric.nearZeros σ p, 0 ≤ u (p x)) (hb : 0 < β)
    (hg : (u ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (hμ : β + 1 < (μ : ℝ)) :
    (∫⁻ x, model.squareDensity u x ∂ν) = 0 := by
  obtain ⟨ψ,χ,hψ,hχ,hbnd⟩ := band_estimates_of_small model hn r hY hσ hlog hs hu hp hl h₀ hb hg
  rw [← model.squareDensity_eq hn hu] at hbnd
  exact Mass.mass_zero (model.continuous_squareDensity u).measurable hψ hχ hμ hbnd

end DivisorNeighborhoods.Kahler
