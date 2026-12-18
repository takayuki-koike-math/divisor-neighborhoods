module

public import Bridges.EdgePolar

/-!
# Reducing (4.5) to the curvature of the smooth metric

Both metrics are arbitrary smooth positive coefficients on a holomorphic
cover. Only a two-sided bound for the Levi form on complex lines remains.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Kahler Ueda
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y U : Set M} {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) {μ : ℕ}

open Coefficients

/-- The inequality −B r^(2μ) Ω ≤ ddᶜψ ≤ B r^(2μ) Ω on the puncture. -/
def Kahler.lineBound (k : Background E M) (Y : Set M) (ψ r : M → ℝ) (μ : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, ∀ v : E,
    |thetaEntry (levi E ψ x) v| ≤ B * r x ^ (2 * μ) * thetaEntry (k.coeff x x) v

namespace Reference

theorem derivatives_iff_lines (k : Background E M) (D : Equations Y L)
    (H₀ Hμ : Reference L) (hY : IsCompact Y) :
    derivativeBounds k Y (Hμ.weight cover D) (H₀.radius cover D) μ ↔
    lineBound k Y (Hμ.weight cover D) (H₀.radius cover D) μ := by
  have hn := eventually_punctured isOpen_univ (subset_univ Y)
  have hpow (x : M) : 0 ≤ H₀.radius cover D x ^ (2 * μ) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  constructor
  · rintro ⟨B,hB,ht⟩
    refine ⟨B,hB,?_⟩
    filter_upwards [ht,hn] with x hx hx'
    exact ((Hμ.weight_smooth cover D hx'.2).real.unit_iff k x
      (mul_nonneg hB.le (hpow x))).mp hx.2
  · rintro ⟨B,hB,ht⟩
    obtain ⟨C,_,hg⟩ := gradient cover k D H₀ Hμ hY
    refine ⟨max C B,hB.trans_le (le_max_right _ _),?_⟩
    filter_upwards [ht,hn,hg] with x hx hx' hg'
    have hu := ((Hμ.weight_smooth cover D hx'.2).real.unit_iff k x
      (mul_nonneg hB.le (hpow x))).mpr hx
    exact ⟨fun v hv => (hg' v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun v hv => (hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpow x))⟩

open Bundle
open scoped Bundle

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem radius_comparison (D : Equations Y L) (H₀ Hμ : Reference L) (hY : IsCompact Y) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ x in punctured Y,
      c * H₀.radius cover D x ^ 2 ≤ Real.exp (-Hμ.weight cover D x) ∧
      Real.exp (-Hμ.weight cover D x) ≤ B * H₀.radius cover D x ^ 2 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K,hK,hi,_⟩ := exists_compact_between hY isOpen_univ (subset_univ Y)
  let p := (Subtype.val : ↥(interior K \ {z | D.sectionD cover z = 0}) → M)
  have hi' : {z | D.sectionD cover z = 0} ⊆ interior K := (D.zero_set cover) ▸ hi
  have hr : Region (D.sectionD cover) p K := Region.shrink hK hi'
  obtain ⟨c,B,hc,hB,hb⟩ := Metric.squared_comparison (Hμ.metric cover) (H₀.metric cover)
    (D.sectionD cover) p hK hr.inside hr.nonzero
  have he := hr.map_nearZeros.trans (congrArg punctured (D.zero_set cover).symm)
  refine ⟨c,B,hc,hB,?_⟩
  rw [← he,eventually_map]
  exact Eventually.of_forall hb

/-- There is no gradient or radius comparison hypothesis in the right side. -/
theorem estimates_iff_lines (k : Background E M) (D : Equations Y L)
    (H₀ Hμ : Reference L) (hY : IsCompact Y) :
    Estimates45 k Y (Hμ.weight cover D) (H₀.radius cover D) μ ↔
    lineBound k Y (Hμ.weight cover D) (H₀.radius cover D) μ := by
  rw [← derivatives_iff_lines cover k D H₀ Hμ hY]
  refine ⟨Estimates45.bounds,?_⟩
  rintro ⟨B,hB,ht⟩
  obtain ⟨c,C,hc,hC,hr⟩ := radius_comparison cover D H₀ Hμ hY
  refine ⟨c,max C B,hc,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hr,ht] with x hx ht'
  have hpow : 0 ≤ H₀.radius cover D x ^ (2 * μ) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  refine ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    fun v hv => (ht'.1 v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    fun v hv => (ht'.2 v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)⟩

end Reference
end DivisorNeighborhoods
