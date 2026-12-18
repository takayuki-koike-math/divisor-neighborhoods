module

public import Bridges.OpenLength
public import Bridges.OpenBundle
public import Bridges.LectureMass

/-!
# The smooth curvature of a line metric, without a chosen divisor

Changing the holomorphic frame contributes a pluriharmonic logarithm.
The same calculation applied to a nonzero section gives the punctured
weight formula. The curvature itself makes sense on the entire manifold.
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

open Exterior Coefficients

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
/-- A holomorphic change of frame leaves ddᶜ of the weight invariant. -/
theorem Kahler.levi_log_mul {a b : M → ℝ} {g : M → ℂ} {x : M}
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ a x) (hp : 0 < a x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) (hn : g x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, b y = a y * ‖g y‖ ^ 2) :
    levi E (fun z => -Real.log (b z)) x = levi E (fun z => -Real.log (a z)) x := by
  let e := chartAt E x
  let w := g ∘ e.symm
  let u := localFn E (fun z => -Real.log (a z)) x
  let F := fun z => ((-1 / 2 * u z : ℝ) : ℂ)
  have hx : x ∈ e.source := mem_chart_source E x
  have hv : e.symm (e x) = x := e.left_inv hx
  have hw : AnalyticAt ℂ w (e x) := Coordinates.analytic_pull hg
  have hw' : w (e x) ≠ 0 := by simpa only [w,Function.comp_apply,hv] using hn
  have hs : ContDiffAt ℝ ∞ u (e x) := by
    have h' : (a ∘ e.symm) (e x) ≠ 0 := by simpa only [Function.comp_apply,hv] using hp.ne'
    exact ((Coordinates.smooth_pull ha).log h').neg
  have hF : ContDiffAt ℝ 2 F (e x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.mul (hs.of_le (by simp)))
  have hf : Connection.metricWeight F = u := by
    funext z
    simp [F,Connection.metricWeight]
    ring
  have htv := (e.continuousAt_symm (e.map_source hx)).tendsto
  rw [hv] at htv
  have hlog : localFn E (fun z => -Real.log (b z)) x =ᶠ[𝓝 (e x)] Curvature.weight w u := by
    filter_upwards [htv.eventually he, htv.eventually (ha.continuousAt.eventually_ne hp.ne'),
      htv.eventually (hg.continuousAt.eventually_ne hn)] with z hz haz hgz
    change -Real.log (b (e.symm z)) =
      -Real.log (a (e.symm z)) - Real.log (‖g (e.symm z)‖ ^ 2)
    rw [hz,Real.log_mul haz (pow_ne_zero _ (norm_ne_zero_iff.mpr hgz))]
    ring
  have hd := (Connection.theta_eq_ddc_weight hw hw' hF).symm.trans (Connection.theta_eq_ddc hF)
  rw [hf] at hd
  exact (Connection.ddc_congr hlog).trans hd

namespace Reference

/-- Local weight of the metric in a holomorphic frame. -/
def frameWeight (H : Reference L) (i : J) (x : M) := -Real.log (H.r i x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem frameWeight_smooth (H : Reference L) {i : J} {x : M} (hi : x ∈ W i) :
    SmoothAt E (H.frameWeight i) x := by
  have hr := (H.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi)
  have hl : ContDiffAt ℝ ∞ Real.log (H.r i x) := Real.contDiffAt_log.mpr (H.pos i x hi).ne'
  exact Coordinates.smooth_pull ((hl.contMDiffAt.comp x hr).neg)

/-- Normalized curvature in the chosen coordinates at x. It is defined
without any equations for a divisor and without division at a zero. -/
def curvature (H : Reference L) (x : M) : Piece E 2 :=
  levi E (H.frameWeight (cover x).choose) x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem curvature_frame (H : Reference L) {i : J} {x : M} (hi : x ∈ W i) :
    H.curvature cover x = levi E (H.frameWeight i) x := by
  let j := (cover x).choose
  have hj : x ∈ W j := (cover x).choose_spec
  have hx := ((L.isOpen i).inter (L.isOpen j)).mem_nhds (show x ∈ W i ∩ W j from ⟨hi,hj⟩)
  exact levi_log_mul ((H.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi))
    (H.pos _ _ hi) ((L.hol i j).contMDiffAt hx) (L.ne _ _ _ ⟨hi,hj⟩)
    (Filter.eventually_of_mem hx fun z hz => H.change i j z hz)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem curvature_real (H : Reference L) (x : M) : Real11 (H.curvature cover x) :=
  (H.frameWeight_smooth (cover x).choose_spec).real

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem curvature_off (H : Reference L) (D : Equations Y L) {x : M} (hx : x ∉ Y) :
    H.curvature cover x = levi E (H.weight cover D) x := by
  obtain ⟨i,hi⟩ := cover x
  have ho := (L.isOpen i).mem_nhds hi
  rw [H.curvature_frame cover hi]
  exact (levi_log_mul (b := fun z => H.radius cover D z ^ 2) ((H.smooth i).contMDiffAt ho)
    (H.pos _ _ hi) ((D.hol i).contMDiffAt ho) (mt (D.support i x hi).mpr hx)
    (Filter.eventually_of_mem ho fun _ hz => H.radius_sq cover D hz)).symm

end Reference
end DivisorNeighborhoods
