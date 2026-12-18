module

public import Bridges.EdgeAcross

/-!
# Removing the sign condition on the function

The first integration by parts uses an outer support condition on the
Levi form. Hence the lower cutoff can be chosen below the value at any
specified point, even when the function is unbounded below elsewhere.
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

variable {u : M → ℝ} {β : ℝ}

namespace Kahler

/-- The function is bounded below and pluriharmonic near the outer
boundary. Both hypotheses concern only the interior of the domain. -/
def OuterLevi (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] (u : M → ℝ) (U Y : Set M) : Prop :=
  ∃ (a : ℝ) (T : Set M), IsCompact T ∧ T ⊆ U ∧
    ∀ x ∈ U \ Y, x ∉ T → a ≤ u x ∧ levi E u x = 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem OuterZero.levi (hz : OuterZero u U Y)
    (hY : IsClosed Y) (ho : IsOpen U) (hk : IsCompact (closure U)) : OuterLevi E u U Y := by
  obtain ⟨T,hT,hsub,hT'⟩ := hz.zero_off hY ho hk
  refine ⟨0,T,hT,hsub,?_⟩
  intro x hx hn
  have h := hT' x hx hn
  exact ⟨h.self_of_nhds.ge,levi_of_zero h⟩

end Kahler

namespace Reference
open Bundle
open scoped Bundle

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem radius_small (H₀ : Reference L) (D : Equations Y L) :
    ∀ᶠ x in punctured Y, 0 < H₀.radius cover D x ∧ H₀.radius cover D x ≤ 1 := by
  have hc : Continuous (H₀.radius cover D) :=
    (H₀.metric cover).metricNorm_continuous.comp (D.section_continuous cover)
  rw [punctured,eventually_inf_principal,eventually_nhdsSet_iff_forall]
  intro y hy
  have hv : D.sectionD cover y = 0 := by rw [D.zero_set cover] at hy; exact hy
  have hh : H₀.radius cover D y < 1 := by
    rw [radius,hv,(H₀.metric cover).metricNorm_zero]; exact zero_lt_one
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with x hx hxy
  refine ⟨(H₀.metric cover).metricNorm_pos _ _ ?_,hx.le⟩
  intro he
  apply hxy
  rw [D.zero_set cover]
  exact he

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem upper_truncations (H₀ : Reference L) (D : Equations Y L)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      u y ≤ B * H₀.radius cover D y ^ (-β)) (c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      0 ≤ (Cutoff.truncate c ∘ u) y ∧
        (Cutoff.truncate c ∘ u) y ≤ B * H₀.radius cover D y ^ (-β) := by
  obtain ⟨B,hB,hh⟩ := hg
  refine ⟨B + |c|,by positivity,?_⟩
  filter_upwards [hh,H₀.radius_small cover D] with x hx ⟨hp,hl⟩
  have hge : 1 ≤ H₀.radius cover D x ^ (-β) := by
    rw [Real.rpow_neg hp.le,one_le_inv₀ (Real.rpow_pos_of_pos hp β)]
    exact Real.rpow_le_one hp.le hl hb
  refine ⟨Cutoff.truncate_nonneg _ _,?_⟩
  rw [Function.comp_apply,add_mul]
  by_cases h : c ≤ u x
  · exact (Cutoff.truncate_le_sub h).trans (by
      linarith [neg_le_abs c,mul_le_mul_of_nonneg_left hge (abs_nonneg c)])
  rw [Cutoff.truncate_zero (le_of_not_ge h)]
  positivity

end Reference
end DivisorNeighborhoods
