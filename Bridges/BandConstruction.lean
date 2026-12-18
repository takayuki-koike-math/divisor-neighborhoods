module

public import Bridges.BandRealization

/-!
# LocalForms before positivity and quantitative estimates

Only smoothness and the outer support condition enter. The positivity
of the complex Hessian, power growth, finite-order trivializations and
curvature bounds are irrelevant for the construction itself.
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
    [T2Space M] {K : Set M}

omit [T2Space M] in
theorem HasLocalForms.integrations {Ω : Kahler.Form (H n) M}
    (e : HasLocalForms Ω p ν u g σ χ) :
    let f := potential g σ
    ∀ᶠ s in atTop, MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s (matrixField Ω.toBackground p)
      (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  obtain ⟨_,_,_,_,_,_,_,_,d,_,hr⟩ := e
  let := d.ringB
  intro f
  filter_upwards [hr] with s hs
  obtain ⟨q,hq⟩ := hs
  exact matrix_integrations hq.eval hq.matrices

variable [BorelSpace X]

theorem localForms_of_volume (Ω : Kahler.Form (H n) M) (hn : 2 ≤ n)
    (hv : Ω.IsVolume p ν) (r : Region σ p K) (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hf : Regular (H n) p (potential g σ)) (hu : Regular (H n) p u)
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi (H n) u (p x) = 0)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) :
    HasLocalForms Ω p ν u g σ χ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  obtain ⟨hν,_,j,hd,I,cs,im,c,C,U,hv'⟩ := hv
  rw [dimension] at hd
  let b : H n ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (H n)
  have hj : 2 * Fintype.card (Fin n) = j+1 := by rw [Fintype.card_fin,hd]
  let m := U.model (b := b) C r.embedding.continuous Ω.isKahler hj hv'
  exact ⟨hu,j,hd,I,cs,im,c,C,localForms_matrix m hn hu hf hc hχ (r.levi_cut hY hσ hl g)⟩

end DivisorNeighborhoods.Lecture
