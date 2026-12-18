module

public import Bridges.BandLevels

/-!
# The former local inputs with specified matrix values

This ties the existence of LocalForms to the eight trace identities.
The integrating measure, cutoffs, calculus and levels are the same
in both descriptions.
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

/-- The geometric implementation of the previous LocalForms interface.
The reading of a level works in every ambient chart containing the point. -/
theorem localForms_matrix (m : Kahler.Model C p ν k b) (hn : 2 ≤ n)
    (hu : Regular (H n) p u) (hf : Regular (H n) p (potential g σ))
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    (hs : ∀ᶠ s in atTop, ∃ S : Set X, IsCompact S ∧
      (∀ x, x ∉ S → Metric.logWeight g σ p x ≤ s + 1 → levi (H n) u (p x) = 0) ∧
      Mass.band (Metric.logWeight g σ p) s ⊆ S) :
    ∃ d : Reduction.LocalForms (H n) C σ p ν (u ∘ p)
      (leviSpectrum k b hu) g χ (fun y => k.length y.val),
      letI := d.ringB
      (∀ y, d.U y = univ) ∧
      ∀ᶠ s in atTop, ∃ q : Level d.volume (potential g σ ∘ p) χ s,
        ChartValues q k (leviSpectrum k b hu) := by
  have hr : ∀ᶠ s in atTop, ∃ q : Level (m.volume hu) (potential g σ ∘ p) χ s,
      ChartValues q k (leviSpectrum k b hu) := by
    filter_upwards [hs] with s ht
    obtain ⟨S,hS,hi,ho⟩ := ht
    exact chart_values m hn hu hf hc hχ hS hi ho
  refine ⟨⟨m.B,m.D,m.rep,m.volume hu,fun _ => univ,fun _ => univ_mem,?_⟩,
    fun _ => rfl,hr⟩
  filter_upwards [hr] with s ht
  obtain ⟨q,hq⟩ := ht
  exact ⟨q,hq.eval,hq.bulk,fun x _ y _ hy => hq.axes x y.val hy⟩

end DivisorNeighborhoods.Lecture
