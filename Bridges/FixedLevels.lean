module

public import Bridges.DNFS
public import Bridges.VersionSeven
public import Bridges.LevelSlice

/-!
# Rank and regular levels from one fixed truncation

Keep the same height for the mass computation and the boundary
identity, as in §4 of version 7. The argument with movable heights is
needed here only for the elementary low-dimensional case.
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
    [TopologicalSpace X] {p : X → M} {k : Background E M}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {J F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    {σ : ∀ y, V y} {h : ContinuousMetric F V} {K : Set M} {Φ : M → ℝ}
    {m μ : ℕ} {D : Jet.DivisorData (E := E) {y | σ y = 0} m} {β : ℝ}
open Asymptotics Assembly

namespace Region

/-- A regular value here is regular on the whole punctured region. -/
theorem fixed_levels (hk : k.IsKahler) (r : Region σ p K)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hw : ∀ x, p x ∈ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ∀ z ∈ K, σ z ≠ 0 → SmoothAt E Φ z)
    (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hb : 0 < β) (hμ : β + 1 < (μ : ℝ))
    (hg : (Φ ∘ p) =O[Metric.nearZeros σ p] Order.power (Metric.radius h σ p) β)
    (ext : Extension τ (Ideals.orderFor m μ)) :
    ∃ t : ℝ, (∀ x, t < Φ (p x) → complexRank E Φ (p x) ≤ 1) ∧
      ∀ s, t < s → (∀ x, Φ (p x) = s → diff E Φ (p x) ≠ 0) →
        ∀ x, Φ (p x) = s → TangentialZero E Φ (p x) := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨0,fun x => isEmptyElim x,fun _ _ _ x => isEmptyElim x⟩
  let b := (Module.finBasis ℂ E).equivFun
  let ι := Fin (Module.finrank ℂ E)
  have hreg : Regular E p Φ := fun x => hΦ (p x) (r.inside x) (r.nonzero x)
  by_cases hn : 2 ≤ Fintype.card ι
  swap
  · have hl (x : X) (hx : 0+1 < Φ (p x)) := (hreg x).high (hp x)
      (fun t _ => ((hreg x).truncate_real t).dim_le b |>.trans
        (by change Fintype.card ι ≤ 1; omega)) hx
    exact ⟨0+1,fun x hx => (hreg x).complexRank_eq.symm ▸ (hl x hx).1,
      fun _ hs hr x hx => (hl x (hx.symm ▸ hs)).2 (hr x hx)⟩
  let n := 2 * Fintype.card ι - 1
  have hd : 2 * Fintype.card ι = n+1 := by dsimp [n]; omega
  have he := r.open_embedding hY
  have : T2Space X := he.isEmbedding.t2Space
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : SecondCountableTopology X := he.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace X := he.locallyCompactSpace
  have : SigmaCompactSpace X := inferInstance
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨A,_,_,_,c,C,U,ν,hν,hνp,hv,hv'⟩ :=
    oriented_domain_bounded b hd he hk r.closure_compact r.inside
  let model := U.model (b := b) C he.continuous hk hd hv
  have hcont : ContinuousOn Φ (K \ {y | σ y = 0}) :=
    fun y hy => (hΦ y hy.1 hy.2).continuous.continuousWithinAt
  obtain ⟨c₀,hc₀,ho⟩ := r.threshold hcont
  have HW := wedge_zero_rank_le_one model hn r P τ hY hc hw hσ hreg hcont hp ht hb hg ext hc₀ ho hμ
  refine ⟨c₀+1,?_,?_⟩
  · intro x hx
    have heq : ((hreg x).comp (Cutoff.smooth_truncate c₀)).leviRank = (hreg x).leviRank := by
      unfold SmoothAt.leviRank
      rw [← ((hreg x).comp (Cutoff.smooth_truncate c₀)).real.matrix_rank b,
        ← (hreg x).real.matrix_rank b]
      exact rank_congr b ((hreg x).truncate_eq hx) _ _
    rw [(hreg x).complexRank_eq,← heq]
    exact (HW x).2
  · intro s hs hr
    exact Boundary.high_regular U C hk r hreg hcont ho ht hp b hn hd
      (fun i y hy => (hv'.bounds i y hy).1) (fun x => (HW x).1) hs hr

end Region
end DivisorNeighborhoods.Kahler
