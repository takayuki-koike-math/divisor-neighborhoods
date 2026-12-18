module

public import Bridges.Reference
public import Bridges.MetricLemma

/-!
# Smooth Hermitian metrics on holomorphic line cocycles
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Function
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {J : Type} {W : J → Set M} (L : Flat.LineCocycle (E := E) W)

/-- Patch the constant metric in every holomorphic frame. The weight of
frame `i` is the locally finite average of `‖g k i‖²`, so it is smooth even
when nothing is specified for the transition functions off the overlaps. -/
theorem Flat.LineCocycle.exists_reference [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] (cover : ∀ x : M, ∃ i, x ∈ W i) : Nonempty (Reference L) := by
  let := Gluing.real_manifold E M
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ W
    L.isOpen (fun x _ => mem_iUnion.mpr (cover x))
  let s : J → J → M → ℝ := fun i k x => ‖L.g k i x‖ ^ 2
  refine ⟨⟨fun i x => ∑ᶠ k, ρ k x • s i k x,?_,?_,?_⟩⟩
  · intro i x hx
    refine ρ.finsum_smul_mem_convex (g := s i) (mem_univ x) ?_ (convex_Ioi (0 : ℝ))
    intro k hk
    have hmem : x ∈ W k := hρ k (subset_tsupport _ hk)
    exact pow_pos (norm_pos_iff.mpr (L.ne k i x ⟨hmem,hx⟩)) _
  · intro i x hx
    refine (ρ.contMDiffAt_finsum (g := s i) (n := ⊤) (x₀ := x) ?_).contMDiffWithinAt
    intro k hk
    have hg := (L.hol k i).contMDiffAt
      (((L.isOpen k).inter (L.isOpen i)).mem_nhds (show x ∈ W k ∩ W i from ⟨hρ k hk,hx⟩))
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (L.g k i x) := contDiffAt_id.norm_sq ℂ
    exact hn.contMDiffAt.comp x (Patching.real_smooth hg)
  · intro i j x hx
    rw [finsum_mul]
    apply finsum_congr
    intro k
    by_cases hk : ρ k x = 0
    · simp [hk]
    have ht : x ∈ W k := hρ k (subset_tsupport _ hk)
    simp only [s,smul_eq_mul,← L.law k i j x ⟨⟨ht,hx.1⟩,hx.2⟩,norm_mul,mul_pow,mul_assoc]

end DivisorNeighborhoods
