module

public import Bridges.CollarV7Model

/-!
# A single oriented atlas and algebra for a whole family of metrics

Choose the dimension, atlas and integration model before the metric,
test function or cutoff. The height at which the band is necessarily
compact depends on the metric alone for this fixed domain.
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

/-- Levi forms are only tested along the image. -/
def SupportedLevi (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] (σ : ∀ y, V y) (p : X → M) (u : M → ℝ) : Prop :=
  ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
    ∀ x, p x ∉ T → levi E u (p x) = 0

def CommonModel (Ω : Kahler.Form (H n) M) (p : X → M) (ν : Measure X)
    (G : ι → ContinuousMetric F V) (σ : ∀ y, V y) : Prop :=
  let b : H n ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (H n)
  ∃ (_ : IsFiniteMeasure ν) (r : ℕ), 2 * n = r+1 ∧
    ∃ (I : Type) (_ : ChartedSpace (ANNS.BoxFormStokes.Model r) X)
      (_ : IsManifold 𝓘(ℝ,ANNS.BoxFormStokes.Model r) ∞ X)
      (c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r))
      (C : OrientedCover c) (m : Kahler.Model C p ν Ω.toBackground b),
      ∀ i, (∃ a : ℝ, 0 < a ∧ ∀ s ≥ a, IsCompact (Mass.band (potential (G i) σ ∘ p) s)) ∧
        ∀ u : M → ℝ, Regular (H n) p u → SupportedLevi (H n) σ p u →
        ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → Mass.Cutoff χ → OnModel m u (G i) σ χ

theorem CommonModel.compact_tail (h : CommonModel Ω p ν G σ) (i : ι) :
    ∃ a : ℝ, 0 < a ∧ ∀ s ≥ a, IsCompact (Mass.band (potential (G i) σ ∘ p) s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := h
  exact (hh i).1

theorem CommonModel.realize (h : CommonModel Ω p ν G σ) (i : ι)
    (hu : Regular (H n) p u) (hl : SupportedLevi (H n) σ p u)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) :
    let f := potential (G i) σ
    HasLocalForms Ω p ν u (G i) σ χ ∧
    ∀ s : ℝ, IsCompact (Mass.band (f ∘ p) s) →
      MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s (matrixField Ω.toBackground p)
        (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  obtain ⟨ht,j,hd,I,cs,im,c,C,m,hh⟩ := h
  obtain ⟨⟨a,_,ha⟩,he⟩ := hh i
  have hm := he u hu hl χ hc hχ
  have hb := eventually_atTop.mpr ⟨a,ha⟩
  obtain ⟨hr,d,_,he',hq⟩ := hm.localForms hb
  intro f
  refine ⟨⟨hr,j,hd,I,cs,im,c,C,d,he',?_⟩,fun _ hs => hm.integrations hs⟩
  exact hb.mono hq

variable [T2Space M]

theorem commonModel_of_volume (Ω : Kahler.Form (H n) M) (hn : 2 ≤ n)
    (hv : Ω.IsVolume p ν) (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (G : ι → ContinuousMetric F V)
    (hf : ∀ i, Regular (H n) p (potential (G i) σ)) :
    CommonModel Ω p ν G σ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  obtain ⟨hν,_,j,hd,I,cs,im,c,C,U,hv'⟩ := hv
  rw [dimension] at hd
  let b : H n ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (H n)
  have hj : 2 * Fintype.card (Fin n) = j+1 := by rw [Fintype.card_fin,hd]
  let m := U.model (b := b) C r.embedding.continuous Ω.isKahler hj hv'
  refine ⟨hν,j,hd,I,cs,im,c,C,m,?_⟩
  intro i
  refine ⟨r.compact_tail hY hσ (G i),?_⟩
  intro u hu hl χ hc hχ
  exact onModel_of_compact m hn r hσ hu (hf i) hl hc hχ

end DivisorNeighborhoods.Lecture
