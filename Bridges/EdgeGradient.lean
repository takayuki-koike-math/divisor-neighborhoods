module

public import Bridges.BandDivisor

/-!
# The automatic parts of (4.5)

At every point of the support use a holomorphic equation w, with arbitrary
multiplicities, and the smooth local coefficient of the metric. Multiply
the derivative by |w| before taking bounds. No lower bound on |dw| enters.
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

namespace Reference

/-- A local chart centered at y suffices even at a singular point of Y.
The right hand side remains bounded after multiplication by the squared
reference radius. -/
theorem local_gradient (k : Background E M) (D : Equations Y L)
    (H₀ Hμ : Reference L) (y : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 y, x ∉ Y →
      ∀ v : E, (k.length x).size x v ≤ 1 →
        ‖diff E (Hμ.weight cover D) x v‖ ^ 2 ≤ C * (H₀.radius cover D x ^ 2)⁻¹ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨i,hi⟩ := cover y
  let e := chartAt E y
  let w := D.w i ∘ e.symm
  let a := fun z => -Real.log (Hμ.r i (e.symm z))
  let b := H₀.r i ∘ e.symm
  have hy : y ∈ e.source := mem_chart_source E y
  have ho := (L.isOpen i).mem_nhds hi
  have hw : ContDiffAt ℝ 1 w (e y) :=
    (Coordinates.analytic_pull ((D.hol i).contMDiffAt ho)).restrictScalars.contDiffAt
  have ha : ContDiffAt ℝ 1 a (e y) := by
    have hr := Coordinates.smooth_pull ((Hμ.smooth i).contMDiffAt ho)
    apply ((hr.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).log _).neg
    simpa only [Function.comp_apply,e, (chartAt E y).left_inv hy] using (Hμ.pos i y hi).ne'
  have hb : ContinuousAt b (e y) :=
    (Coordinates.smooth_pull ((H₀.smooth i).contMDiffAt ho)).continuousAt
  let F := fun z => (‖fderiv ℝ a z‖ * ‖w z‖ + 2 * ‖fderiv ℝ w z‖) ^ 2 * b z
  have hF : ContinuousAt F (e y) :=
    ((((ha.continuousAt_fderiv one_ne_zero).norm.mul hw.continuousAt.norm).add
      (continuousAt_const.mul (hw.continuousAt_fderiv one_ne_zero).norm)).pow 2).mul hb
  have hF' : ∀ᶠ z in 𝓝 (e y), F z < |F (e y)| + 1 :=
    hF.eventually (gt_mem_nhds (by linarith [le_abs_self (F (e y))]))
  obtain ⟨R,hR,hk⟩ := (k.length y).bound
  refine ⟨(|F (e y)| + 1) * R ^ 2,by positivity,?_⟩
  have ht := e.continuousAt hy
  filter_upwards [hk, e.open_source.mem_nhds hy, ho, ht.eventually hF',
    ht.eventually (hw.eventually (by simp)), ht.eventually (ha.eventually (by simp))]
    with x hkx hx hxi hFx hwx hax hn v hv
  have hnw : w (e x) ≠ 0 := by
    rw [show w (e x) = _ from congrArg (D.w i) (e.left_inv hx)]
    exact mt (D.support i x hxi).mpr hn
  have heq : localFn E (Hμ.weight cover D) y =ᶠ[𝓝 (e x)] Curvature.weight w a := by
    have hi' : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ W i := by
      apply (e.continuousAt_symm (e.map_source hx)).eventually (p := fun t => t ∈ W i)
      rw [e.left_inv hx]
      exact (L.isOpen i).mem_nhds hxi
    filter_upwards [hi',hwx.continuousAt.eventually_ne hnw] with z hz hnz
    change -Real.log (Hμ.radius cover D (e.symm z) ^ 2) =
      -Real.log (Hμ.r i (e.symm z)) - Real.log (‖D.w i (e.symm z)‖ ^ 2)
    change D.w i (e.symm z) ≠ 0 at hnz
    rw [radius_sq cover _ _ hz,Real.log_mul (Hμ.pos _ _ hz).ne'
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hnz))]
    ring
  have hrad : H₀.radius cover D x ^ 2 = b (e x) * ‖w (e x)‖ ^ 2 := by
    simp only [b,w,Function.comp_apply,e.left_inv hx,radius_sq cover _ _ hxi]
  have hbx : 0 < b (e x) := by
    simpa only [b,Function.comp_apply,e.left_inv hx] using H₀.pos i x hxi
  let T := fderiv ℝ (Curvature.weight w a) (e x)
  have hT : ‖T‖ ^ 2 * H₀.radius cover D x ^ 2 ≤ |F (e y)| + 1 := by
    rw [hrad, show ‖T‖ ^ 2 * (b (e x) * ‖w (e x)‖ ^ 2) =
      (‖T‖ * ‖w (e x)‖) ^ 2 * b (e x) by ring]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Curvature.weight_derivative (hwx.differentiableAt one_ne_zero)
        (hax.differentiableAt one_ne_zero) hnw) 2) hbx.le).trans hFx.le
  have hpos : 0 < H₀.radius cover D x ^ 2 := by
    rw [hrad]
    exact mul_pos hbx (pow_pos (norm_pos_iff.mpr hnw) _)
  have hv' := hkx (Kahler.change E x y v) ((size_change k hx v) ▸ hv)
  rw [(Hμ.weight_smooth cover D hn).diff_change hx,ContinuousLinearMap.comp_apply,
    heq.fderiv_eq,← div_eq_mul_inv,le_div_iff₀ hpos]
  calc
    _ ≤ (‖T‖ * R) ^ 2 * H₀.radius cover D x ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))) 2) hpos.le
    _ = ‖T‖ ^ 2 * H₀.radius cover D x ^ 2 * R ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hT (sq_nonneg _)

theorem gradient (k : Background E M) (D : Equations Y L)
    (H₀ Hμ : Reference L) (hY : IsCompact Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in punctured Y,
      ∀ v : E, (k.length x).size x v ≤ 1 →
        ‖diff E (Hμ.weight cover D) x v‖ ^ 2 ≤ C * (H₀.radius cover D x ^ 2)⁻¹ := by
  let P := fun (_ : Y) (x : M) (C : ℝ) => x ∉ Y →
    ∀ v : E, (k.length x).size x v ≤ 1 →
      ‖diff E (Hμ.weight cover D) x v‖ ^ 2 ≤ C * (H₀.radius cover D x ^ 2)⁻¹
  obtain ⟨_,C,hC,hc⟩ := Gluing.finite_constants hY (fun _ => 0) P
    (fun _ _ _ _ h h' hn v hv => (h' hn v hv).trans (mul_le_mul_of_nonneg_right h (by positivity)))
    (fun y => local_gradient cover k D H₀ Hμ y)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc.filter_mono (show punctured Y ≤ 𝓝ˢ Y from inf_le_left),
    eventually_punctured isOpen_univ (subset_univ Y)] with x ⟨_,_,_,h⟩ hx
  exact h hx.2

end Reference
end DivisorNeighborhoods
