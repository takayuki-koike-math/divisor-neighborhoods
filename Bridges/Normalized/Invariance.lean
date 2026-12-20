module

public import Bridges.Normalized.GammaExample

/-!
# Boundary of the invariant compact set in Koike–Ogawa, §5

Use the open partial homeomorphism representing the marked holonomy
to transport the frontier. The maximum modulus principle for the
identity supplies a nonzero boundary point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Set

theorem invariant_boundary {z : Circle} {K : Set ℂ} (hc : IsCompact K)
    (hs : K ⊆ (MarkedFiber.model z).f.source) (he : holonomy z '' K = K) :
    BijOn (holonomy z) (frontier K) (frontier K) := by
  rw [← MarkedFiber.fiber] at he ⊢
  let f := (MarkedFiber.model z).f
  have ht : K ⊆ f.target := by
    rw [← he]
    exact (f.mapsTo.mono_left hs).image_subset
  have him : f.IsImage K K := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [inter_eq_self_of_subset_right hs, inter_eq_self_of_subset_right ht]
    exact he
  have hs' := hc.isClosed.frontier_subset.trans hs
  have ht' := hc.isClosed.frontier_subset.trans ht
  have he' := him.frontier.image_eq
  rw [inter_eq_self_of_subset_right hs', inter_eq_self_of_subset_right ht'] at he'
  simpa only [he'] using (f.injOn.mono hs').bijOn_image

theorem nonzero_boundary {K : Set ℂ} (hc : IsCompact K) (hne : ∃ y ∈ K, y ≠ 0) :
    ∃ y ∈ frontier K, y ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := hne
  obtain ⟨y, hy, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm (f := id)
    hc.isBounded ⟨x, hx⟩ differentiable_id.diffContOnCl
  exact ⟨y, hy, norm_pos_iff.mp ((norm_pos_iff.mpr hx0).trans_le (hm (subset_closure hx)))⟩

end DivisorNeighborhoods.Gamma.Family.Tubes
