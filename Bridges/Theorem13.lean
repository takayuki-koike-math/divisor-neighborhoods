module

public import Bridges.Ambient

/-!
# The finite-type criterion of v7, Theorem 1.3(1)

The nonzero divisor has a point of its support at which the divisor ideal
is nonzero. This excludes the vacuous case of an empty punctured germ.
No reference to chart frames, Stokes data, densities or eigenvalue
functions occurs in the theorem statement.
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

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {k : Background E M}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {J F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]
    {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    {σ : ∀ y, V y} {h : ContinuousMetric F V} {U : Set M} {Φ : M → ℝ}
    {m μ : ℕ} {D : Jet.DivisorData (E := E) {y | σ y = 0} m} {β : ℝ}
open Asymptotics Assembly

open Ueda

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem punctured_of_ideal {Y : Set M} {D : Jet.DivisorData (E := E) Y m}
    (hD : ∃ y : Y, D.ideal y ≠ ⊥) : (punctured Y).NeBot := by
  obtain ⟨y,hy⟩ := hD
  apply punctured_nontrivial.mpr
  intro ho
  apply hy
  apply eq_bot_iff.mpr
  intro a ha
  have hm : a ∈ centerStalkIdeal 𝓘(ℂ,E) Y y.val := by
    have hd := (D.cofinal y 1).2
    rw [pow_one,pow_one] at hd
    exact hd ha
  obtain ⟨g,he,_⟩ := a.property
  rw [mem_centerStalkIdeal_representative 𝓘(ℂ,E) Y y.val a g he,
    nhdsWithin_eq_nhds.mpr (ho.mem_nhds y.property)] at hm
  change a = 0
  apply Subtype.ext
  rw [← he]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  exact hm

/-- Theorem 1.3(1) in local divisor and comparison bundle coordinates.
The ambient manifold is the chosen Kähler neighborhood. The rank
condition already implies complex dimension at least two. -/
theorem theorem13_one (hk : k.IsKahler)
    (P : Presentation D L h σ) (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hU : IsOpen U) (hu : {y | σ y = 0} ⊆ U)
    (hΦ : ∀ y ∈ U \ {y | σ y = 0}, SmoothAt E Φ y)
    (hp : ∀ y ∈ U \ {y | σ y = 0}, ∀ v, 0 ≤ thetaEntry (levi E Φ y) v)
    (ht : Tendsto Φ (punctured {y | σ y = 0}) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured {y | σ y = 0},
      Φ y ≤ B * h.metricNorm y (σ y) ^ (-β))
    (hD : ∃ y, D.ideal y ≠ ⊥)
    (hr : ∀ y (hy : y ∈ U \ {y | σ y = 0}), 2 ≤ (hΦ y hy).leviRank) :
    ∃ j : ℕ, 1 ≤ j ∧ IsEmpty (Extension τ j) := by
  have : (punctured {y | σ y = 0}).NeBot := punctured_of_ideal hD
  apply finite_type_frequently hk P τ hY hc hσ hU hu hΦ hp ht hb hg
  exact (eventually_punctured hU hu).frequently.mono fun y hy => ⟨hΦ y hy,hr y hy⟩

end DivisorNeighborhoods.Kahler
