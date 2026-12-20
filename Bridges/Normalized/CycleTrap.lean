module

public import Bridges.Normalized.CyclePair

/-!
# The contracting half-orbit near a non-neutral cycle (Forum, Remark 3.4)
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

namespace Cycle

variable {f g : ℂ → ℂ} {x : ℂ} {m : ℕ} {ε : ℝ}

theorem Pair.not_zero (H : Pair f g ε) (h : ∀ j : ℕ, j < m → ‖f^[j] x‖ < ε)
    (hx : x ≠ 0) : f^[m] x ≠ 0 := by
  intro e
  have he := H.cancel h
  rw [e,Function.iterate_fixed H.back] at he
  exact hx he.symm

private theorem shrink {F : ℂ → ℂ} (hd : DifferentiableAt ℂ F x)
    (hx : F x = x) (hd' : ‖deriv F x‖ < 1) :
    ∀ᶠ y in 𝓝 x, dist (F y) x ≤ dist y x := by
  filter_upwards [hd.hasDerivAt.isLittleO.def (sub_pos.mpr hd')] with y hy
  simp only [smul_eq_mul,hx] at hy
  rw [dist_eq_norm,dist_eq_norm]
  have hb := norm_sub_norm_le (F y - x) ((y - x) * deriv F x)
  rw [norm_mul] at hb
  nlinarith

/-- All iterates of nearby points stay in a compact annulus. -/
theorem Pair.trap (H : Pair f g ε) (hx : x ≠ 0) (hm : 0 < m)
    (hp : f^[m] x = x) (h : ∀ j : ℕ, j ≤ m → ‖f^[j] x‖ < ε)
    (hd : ‖deriv (f^[m]) x‖ < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ y in 𝓝 x, ∀ j : ℕ, b ≤ ‖f^[j] y‖ ∧ ‖f^[j] y‖ < ε := by
  have near : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ j ∈ Iic m, b < ‖f^[j] x‖ := by
    apply (eventually_all_finite (finite_Iic m)).mpr
    intro j hj
    have hn := H.not_zero (m := j) (fun i hi => h i (hi.le.trans hj)) hx
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hn))
  obtain ⟨b,hb,hb'⟩ := (Eventually.and (show ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin) near).exists
  have hc (j : ℕ) (hj : j ≤ m) := H.iterate (m := j) (x := x)
    (fun i hi => h i (hi.le.trans hj))
  have hu : ∀ᶠ y in 𝓝 x, ∀ j ∈ Iic m, b < ‖f^[j] y‖ ∧ ‖f^[j] y‖ < ε := by
    apply (eventually_all_finite (finite_Iic m)).mpr
    intro j hj
    exact (hc j hj).continuousAt.norm.eventually (Ioo_mem_nhds (hb' j hj) (h j hj))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (hu.and (shrink (hc m le_rfl).differentiableAt hp hd))
  have maps : MapsTo (f^[m]) (Metric.ball x r) (Metric.ball x r) :=
    fun _ hy => (hball hy).2.trans_lt hy
  refine ⟨b,hb,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy j
  have hbnd := (hball (maps.iterate (j / m) hy)).1 (j % m) (Nat.mod_lt j hm).le
  rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div] at hbnd
  exact ⟨hbnd.1.le,hbnd.2⟩

end Cycle

end DivisorNeighborhoods.Gamma.Family.Tubes
