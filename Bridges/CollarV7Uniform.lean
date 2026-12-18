module

public import Bridges.CollarV7Common

/-!
# The estimates from the same LocalForms as the signed identities

The additional positivity and growth hypotheses enter only after the
geometric realization. No second choice of model is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler Forms Transfer Coefficients MeasureTheory Set Filter
open Bundle ANNS.HermitianMetric ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral
open scoped Manifold ContDiff Topology ENNReal Matrix ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 260000

variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X]
    {p : X → M} {ν : Measure X} {u : M → ℝ} {χ : ℝ → ℝ}
    [IsManifold 𝓘(ℂ,H n) ∞ M]
    {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {g : ContinuousMetric F V} {K : Set M}
variable [OpensMeasurableSpace X] {ι : Type} {G : ι → ContinuousMetric F V}
    {Ω : Kahler.Form (H n) M}

variable [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {h : ContinuousMetric F V} {μ : ℕ} {β : ℝ}

theorem HasLocalForms.uniform [IsFiniteMeasure ν] (d : HasLocalForms Ω p ν u g σ χ)
    (r : Region σ p K) (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) (hs : SmallMetric Ω.toBackground g h σ p μ)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi (H n) u (p x)) v)
    (hb : 0 ≤ β) (hg : ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in Metric.nearZeros σ p,
      0 ≤ u (p x) ∧ u (p x) ≤ L * Metric.radius h σ p x ^ (-β)) :
    let f := potential g σ
    UniformBands ν (u ∘ p) (f ∘ p) χ μ β (matrixField Ω.toBackground p)
      (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  intro f
  obtain ⟨hu,_,_,_,_,_,_,_,D,_,hr⟩ := d
  let := D.ringB
  let b := LinearEquiv.refl ℂ (H n)
  have hpos (x : X) (i : Fin n) : 0 ≤ leviSpectrum Ω.toBackground b hu x i :=
    (hu x).real.values_nonneg _ (hp x) i
  have ht := bands_of_charts hpos hc hχ (Nat.cast_nonneg μ) (bandBounds_of_metric r hσ hs) hr
  have hψ := (Metric.continuous_logWeight g σ p hσ r.embedding.continuous r.nonzero).measurable
  obtain ⟨_,hB,hg'⟩ := radius_height g r hσ hb hg
  exact ht.uniform hψ hb hB hg'

theorem CommonModel.radii (d : CommonModel Ω p ν G σ) (i : ι)
    (h : ContinuousMetric F V) (r : Region σ p K)
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V))) :
    RadiusBands (potential (G i) σ ∘ p) (Metric.radius h σ p) := by
  obtain ⟨a,_,ha⟩ := d.compact_tail i
  apply radius_bands (G i) h r hσ
  exact eventually_atTop.mpr ⟨a,fun s hs => ⟨_,ha s hs,Subset.rfl⟩⟩

end DivisorNeighborhoods.Lecture
