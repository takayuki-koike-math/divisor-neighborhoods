module

public import Bridges.BandMetric
public import Bridges.BandCoefficient
public import Bridges.BandInequalities

/-!
# Existence of LocalForms for the Kähler volume

The charted space for real integration, the oriented cover, the
calculus, its realization, the levels and their axes are outputs.
Use the ordinary coordinate basis before taking pointwise frames.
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

/-- A witness for every field of the old interface, with the additional
trace formulas on the same levels in all charts. -/
def HasLocalForms (Ω : Kahler.Form (H n) M) (p : X → M) (ν : Measure X)
    (u : M → ℝ) (g : ContinuousMetric F V) (σ : ∀ y, V y) (χ : ℝ → ℝ) : Prop :=
  let k := Ω.toBackground
  let b : H n ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (H n)
  ∃ (hu : Regular (H n) p u) (r : ℕ), 2 * n = r+1 ∧
    ∃ (I : Type) (_ : ChartedSpace (ANNS.BoxFormStokes.Model r) X)
      (_ : IsManifold 𝓘(ℝ,ANNS.BoxFormStokes.Model r) ∞ X)
      (c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r))
      (C : OrientedCover c)
      (d : Reduction.LocalForms (H n) C σ p ν (u ∘ p)
        (leviSpectrum k b hu) g χ (fun y => k.length y.val)),
      letI := d.ringB
      (∀ y, d.U y = univ) ∧
      ∀ᶠ s in atTop, ∃ q : Level d.volume (potential g σ ∘ p) χ s,
        ChartValues q k (leviSpectrum k b hu)

variable [BorelSpace X]

/-- Derive the full system and the matrix bounds without ever putting a
chosen atlas in the assumptions. -/
theorem bands_of_volume (Ω : Kahler.Form (H n) M) (hn : 2 ≤ n)
    (hv : Ω.IsVolume p ν) (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hf : Regular (H n) p (potential g σ)) (hb : SmallMetric Ω.toBackground g h σ p μ)
    (hu : Regular (H n) p u) (hp : ∀ x v, 0 ≤ thetaEntry (levi (H n) u (p x)) v)
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi (H n) u (p x) = 0)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) :
    HasLocalForms Ω p ν u g σ χ ∧
    MatrixBands ν (u ∘ p) (potential g σ ∘ p) χ μ (matrixField Ω.toBackground p)
      (hessianMatrix n u ∘ p) (hessianMatrix n (potential g σ) ∘ p)
      (gradientMatrix n (potential g σ) ∘ p) := by
  obtain ⟨hν,_,j,hd,I,cs,im,c,C,U,hv'⟩ := hv
  rw [dimension] at hd
  let b : H n ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (H n)
  have hj : 2 * Fintype.card (Fin n) = j+1 := by rw [Fintype.card_fin,hd]
  let m := U.model (b := b) C r.embedding.continuous Ω.isKahler hj hv'
  obtain ⟨h₁,h₂⟩ := model_bands m hn r hY hσ hf hb hu hp hl hc hχ
  exact ⟨⟨hu,j,hd,I,cs,im,c,C,h₁⟩,h₂⟩

end DivisorNeighborhoods.Lecture
