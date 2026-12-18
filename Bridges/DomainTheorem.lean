module

public import Bridges.Realization
public import Bridges.FiniteType

/-!
# Theorem 1.3(1) in an oriented real atlas

The dimensions and the auxiliary frame are now inferred, and the
Kähler model is constructed internally.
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

variable {E M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model n) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {A : Type} {c : A → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model n)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : X → M} {ν : Measure X} {k : Background E M}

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

section Dimension
variable {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [MeasurableSpace X] [OpensMeasurableSpace X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem PointFrames.dimension (L : PointFrames n X E) (b : E ≃ₗ[ℂ] (ι → ℂ)) (x : X) :
    2 * Fintype.card ι = n+1 := by
  have hr : Module.finrank ℝ E = n+1 := by
    let t : ANNS.BoxFormStokes.Model n ≃L[ℝ] E := L x
    rw [← t.toLinearEquiv.finrank_eq]
    change Module.finrank ℝ (Fin (n+1) → ℝ) = _
    rw [Module.finrank_pi,Fintype.card_fin]
  rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex,b.finrank_eq,
    Module.finrank_pi] at hr
  exact hr

end Dimension

theorem Domain.obstruction (U : Domain E c p) (hk : k.IsKahler) (hν : U.HasVolume C k ν) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hμ : β + 1 < (μ : ℝ))
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (hr : ∃ᶠ x in Metric.nearZeros σ p, 1 < (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank) :
    IsEmpty (Extension τ (Ideals.orderFor m μ)) := by
  obtain ⟨x,_⟩ := hr.exists
  let b := (Module.finBasis ℂ E).equivFun
  have hd := (U.frames C).dimension b x
  exact Kahler.obstruction (U.model (b := b) C r.embedding.continuous hk hd hν) r P τ
    hY hc hw hσ hΦ hp ht hb hμ hg hr

theorem Domain.finite_type (U : Domain E c p) (hk : k.IsKahler) (hν : U.HasVolume C k ν) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in Metric.nearZeros σ p,
      Φ (p x) ≤ B * Metric.radius h σ p x ^ (-β))
    (hr : ∃ᶠ x in Metric.nearZeros σ p, 1 < (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank) :
    ∃ j : ℕ, 1 ≤ j ∧ IsEmpty (Extension τ j) := by
  obtain ⟨x,_⟩ := hr.exists
  let b := (Module.finBasis ℂ E).equivFun
  have hd := (U.frames C).dimension b x
  exact Kahler.finite_type (U.model (b := b) C r.embedding.continuous hk hd hν) r P τ
    hY hc hw hσ hΦ hp ht hb hg hr

end DivisorNeighborhoods.Kahler
