module

public import Bridges.Normalized.CycleSegments
public import Bridges.Normalized.AffineLeaf
public import Bridges.Normalized.StripBounds

/-!
# Uniform leaf bound from one end of a long cylinder
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600


/-- The contribution from the compact end tends to zero as the length
grows. In the attracting case read the cylinder in reverse order. -/
theorem segment_bound {z : Circle} (T : StripTest z) {f g : ℂ → ℂ} {ε r : ℝ}
    (H : Cycle.Pair f g ε) (hor : f = holonomy z ∨ g = holonomy z)
    (hu : ∀ a : ℂ, a.im ∈ Icc (0 : ℝ) 1 → ∀ w : ℂ, ‖w‖ ≤ ε → (a,w) ∈ T.U)
    {M : ℝ} (hM : ∀ w : ℂ, r ≤ ‖w‖ → ‖w‖ ≤ ε → ∀ a : ℂ, a.im = 0 → T.f (a,w) ≤ M)
    {y : ℂ} (hs : Cycle.Segments f ε r y) :
    T.g (0,y) ≤ ↑M := by
  obtain ⟨n,b,hb,hw⟩ := hs
  obtain ⟨B,hB⟩ := T.end_bound hb hu
  have hy : y ≠ 0 ∧ ‖y‖ < ε := by
    obtain ⟨w,_,h,e,_⟩ := hw 0
    rw [← e]
    exact h _ (by omega)
  rw [T.agrees _ (hu _ (by simp) _ hy.2.le) hy.1,WithTop.coe_le_coe]
  apply affine_forward (n := n) (B := B)
  intro k hk
  obtain ⟨w,hf,h,he,hb',hr⟩ := hw k
  have hv (j : ℕ) (hj : j ≤ k+n) (a : ℂ) (ha : a.im ∈ Icc (0 : ℝ) 1) :
      (a,w j) ∈ T.U := hu a ha _ (h j hj).2.le
  have ha := hB _ hb' (h 0 (by omega)).2.le
  have ht := hM _ hr (h _ le_rfl).2.le
  rcases hor with e | e
  · subst f
    have h' := affine_leaf_bound T (show k ≤ k+n by omega) (by omega) hf
      (fun j hj => (h j hj).1) hv ha ht
    rw [he,Nat.cast_add] at h'
    linarith
  · subst g
    let v (j : ℕ) := w (k+n-j)
    have hv' (j : ℕ) (hj : j < k+n) : holonomy z (v j) = v (j+1) := by
      have h' := hf (k+n-(j+1)) (by omega)
      rw [show k+n-(j+1)+1 = k+n-j by omega] at h'
      unfold v
      rw [← h',H.left _ (h _ (by omega)).2]
    have h' := affine_leaf_bound T (show n ≤ k+n by omega) (by omega) hv'
      (fun _ _ => (h _ (Nat.sub_le _ _)).1) (fun _ _ => hv _ (Nat.sub_le _ _))
      (A := M) (B := B) (by simpa [v] using ht) (by simpa [v] using ha)
    rw [show v n = y by simpa [v] using he,Nat.cast_add] at h'
    linarith

end DivisorNeighborhoods.Gamma.Family.Tubes
