module

public import Bridges.BandBounds
public import Bridges.MetricMass

/-!
# The simultaneous levels for a logarithmic norm

The same LocalForms witness supplies the matrix identities, the compact
supports for the integrations by parts and the band bounds. No smooth
dependence of any eigenbasis is required.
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

open Bundle ANNS.HermitianMetric

variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]

variable [TopologicalSpace X] [MeasurableSpace X] {r : ℕ}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : X → M} {ν : Measure X} {k : Background (H n) M} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    [OpensMeasurableSpace X] [IsFiniteMeasure ν] {u f : M → ℝ} {s : ℝ} {χ : ℝ → ℝ}

variable [IsManifold 𝓘(ℂ,H n) ∞ M]
    {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {g : ContinuousMetric F V}
    [T2Space M] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {h : ContinuousMetric F V} {K : Set M} {μ : ℕ}

omit [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X] [OpensMeasurableSpace X]
  [IsManifold 𝓘(ℂ,H n) ∞ M] [T2Space M] in
theorem bandBounds_of_metric (r : Region σ p K)
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hb : SmallMetric k g h σ p μ) :
    bandBounds k p (potential g σ) μ := by
  obtain ⟨B,hB,hh⟩ := hb.band r.closure_compact r.inside hσ r.nonzero
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with s hs
  intro x hx
  obtain ⟨y,hy,hv⟩ := hs x hx
  exact ⟨y.val,hy,hv⟩

theorem model_bands (m : Kahler.Model C p ν k b) (hn : 2 ≤ n)
    (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hf : Regular (H n) p (potential g σ)) (hb : SmallMetric k g h σ p μ)
    (hu : Regular (H n) p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi (H n) u (p x)) v)
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi (H n) u (p x) = 0)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) :
    (∃ d : Reduction.LocalForms (H n) C σ p ν (u ∘ p)
      (leviSpectrum k b hu) g χ (fun y => k.length y.val),
      letI := d.ringB
      (∀ y, d.U y = univ) ∧
      ∀ᶠ s in atTop, ∃ q : Level d.volume (potential g σ ∘ p) χ s,
        ChartValues q k (leviSpectrum k b hu)) ∧
    MatrixBands ν (u ∘ p) (potential g σ ∘ p) χ μ (matrixField k p)
      (hessianMatrix n u ∘ p) (hessianMatrix n (potential g σ) ∘ p)
      (gradientMatrix n (potential g σ) ∘ p) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  obtain ⟨d,he,hr⟩ := localForms_matrix m hn hu hf hc hχ (r.levi_cut hY hσ hl g)
  let := d.ringB
  have hpos (x : X) (i : Fin n) : 0 ≤ leviSpectrum k b hu x i :=
    (hu x).real.values_nonneg _ (hp x) i
  exact ⟨⟨d,he,hr⟩,bands_of_charts hpos hc hχ (Nat.cast_nonneg μ) (bandBounds_of_metric r hσ hb) hr⟩

end DivisorNeighborhoods.Lecture
