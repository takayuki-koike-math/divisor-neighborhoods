module

public import Bridges.OrientedDomain

/-!
# The rank estimate on a punctured neighborhood

Only the complex structure and the Kähler data are inputs. In particular,
the choice of real atlas, its orientation, the volume measure, the
exterior differential calculus, the top coefficient identities and the
integrals in LocalForms are all internal to the proof.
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

omit [∀ y, NormedSpace ℂ (V y)] [SigmaCompactSpace M] in
theorem open_embedding (r : Region σ p K) (hY : IsCompact {y | σ y = 0}) :
    Topology.IsOpenEmbedding p := by
  have he : range p = ({y | σ y = 0} ∪ range p) \ {y | σ y = 0} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Or.inr (mem_range_self x),r.nonzero x⟩
    · exact fun h => h.1.resolve_left h.2
  exact ⟨r.embedding,he.symm ▸ r.openSet.sdiff hY.isClosed⟩

/-- The single-order estimate on the affine part of a truncation. -/
theorem high_levels (hk : k.IsKahler) (r : Region σ p K)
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
    ∃ t : ℝ, ∀ x, t < Φ (p x) → (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank ≤ 1 ∧
      RegularFlat E Φ (p x) := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨0,fun x => isEmptyElim x⟩
  let b := (Module.finBasis ℂ E).equivFun
  let ι := Fin (Module.finrank ℂ E)
  by_cases hn : 2 ≤ Fintype.card ι
  swap
  · refine ⟨0+1,?_⟩
    intro x hx
    let hf := hΦ (p x) (r.inside x) (r.nonzero x)
    exact hf.high (hp x) (fun t _ => ((hf.truncate_real t).dim_le b).trans (by change Fintype.card ι ≤ 1; omega)) hx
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
  obtain ⟨A,_,_,_,c,C,U,ν,hν,hνp,hv⟩ :=
    oriented_domain b hd he hk r.closure_compact r.inside
  exact Kahler.high_levels (U.model (b := b) C he.continuous hk hd hv) r P τ
    hY hc hw hσ hΦ hp ht hb hμ hg ext

theorem rank_bound (hk : k.IsKahler) (r : Region σ p K)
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
    ∃ t : ℝ, ∀ x, t < Φ (p x) → (hΦ (p x) (r.inside x) (r.nonzero x)).leviRank ≤ 1 := by
  obtain ⟨t,ht'⟩ := high_levels hk r P τ hY hc hw hσ hΦ hp ht hb hμ hg ext
  exact ⟨t,fun x hx => (ht' x hx).1⟩

end Region
end DivisorNeighborhoods.Kahler
