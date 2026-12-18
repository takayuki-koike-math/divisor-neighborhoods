module

public import Bridges.CollarV7Support

/-!
# LocalForms on one model and every compact band

The volume, integration map, graded algebra and evaluation maps are fixed
before choosing the two functions and the cutoff. Compactness is the only
condition on the individual level.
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
    {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {g : ContinuousMetric F V} {K : Set M}
variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : OrientedCover c} {k : Background (H n) M} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    {m : Kahler.Model C p ν k b}

variable [OpensMeasurableSpace X] [IsFiniteMeasure ν]

/-- A single model for the full range of compact bands. -/
def OnModel (m : Kahler.Model C p ν k b) (u : M → ℝ) (g : ContinuousMetric F V)
    (σ : ∀ y, V y) (χ : ℝ → ℝ) : Prop :=
  ∃ hu : Regular (H n) p u, ∀ s : ℝ, IsCompact (Mass.band (potential g σ ∘ p) s) →
    ∃ q : Level (m.volume hu) (potential g σ ∘ p) χ s, ChartValues q k (leviSpectrum k b hu)

theorem OnModel.integrations (h : OnModel m u g σ χ) {s : ℝ}
    (hs : IsCompact (Mass.band (potential g σ ∘ p) s)) :
    let f := potential g σ
    MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s (matrixField k p)
      (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  obtain ⟨hu,he⟩ := h
  obtain ⟨q,hq⟩ := he s hs
  exact matrix_integrations hq.eval hq.matrices

/-- The legacy structure can be taken on this very ring. -/
theorem OnModel.localForms (h : OnModel m u g σ χ)
    (ht : ∀ᶠ s in atTop, IsCompact (Mass.band (potential g σ ∘ p) s)) :
    ∃ (hu : Regular (H n) p u) (d : Reduction.LocalForms (H n) C σ p ν (u ∘ p)
      (leviSpectrum k b hu) g χ (fun y => k.length y.val)),
        letI := d.ringB
        d.B = m.B ∧ (∀ y, d.U y = univ) ∧
        ∀ s : ℝ, IsCompact (Mass.band (potential g σ ∘ p) s) →
          ∃ q : Level d.volume (potential g σ ∘ p) χ s, ChartValues q k (leviSpectrum k b hu) := by
  obtain ⟨hu,he⟩ := h
  refine ⟨hu,⟨m.B,m.D,m.rep,m.volume hu,fun _ => univ,fun _ => univ_mem,?_⟩,
    rfl,fun _ => rfl,he⟩
  filter_upwards [ht] with s hs
  obtain ⟨q,hq⟩ := he s hs
  exact ⟨q,hq.eval,hq.bulk,fun x _ y _ hy => hq.axes x y.val hy⟩

variable [IsManifold 𝓘(ℂ,H n) ∞ M]

theorem onModel_of_compact (m : Kahler.Model C p ν k b) (hn : 2 ≤ n)
    (r : Region σ p K)
    (hσ : Continuous (fun y => (⟨y,σ y⟩ : TotalSpace F V)))
    (hu : Regular (H n) p u) (hf : Regular (H n) p (potential g σ))
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi (H n) u (p x) = 0)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) :
    OnModel m u g σ χ := by
  obtain ⟨T,hT,hsub,hoff⟩ := hl
  refine ⟨hu,?_⟩
  intro s hs
  obtain ⟨S,hS,he,hb⟩ := r.trim hσ g hT hsub hs
  exact chart_values m hn hu hf hc hχ hS (fun x hx hψ => hoff x (he x hx hψ)) hb

end DivisorNeighborhoods.Lecture
