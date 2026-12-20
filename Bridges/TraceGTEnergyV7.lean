module

public import Bridges.TracePoincareComparisonV7
public import Bridges.TracePoincareMeasureV7

/-!
# Bounds for the Dirichlet graph in boundary coordinates of Lemma 2.3

The chart for the boundary may belong to a different oriented cover
from the measurable frame used for the Dirichlet space. Both compute
the energy of the same Kähler metric and use the same measure.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open Set Filter Kahler MeasureTheory MetricFrame Divergence Poincare
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff InnerProductSpace NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (Box r) X]
    [IsManifold 𝓘(ℝ, Box r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    {C : OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    [IsManifold 𝓘(ℂ,H n) ∞ X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame m Z)
    {J : Type} {d : J → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) d (id : X → X)) (j : J) (D : OrientedCover d)
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume D k μ)

open _root_.Metric

omit [IsManifold 𝓘(ℝ, Box r) ∞ X] in
include hk hd hv in
private theorem chart_integral_bound {p : Box r} {R : ℝ} (hR : 0 < R)
    (ht : closedBall p R ⊆ (d j).target)
    {f : Box r → ℝ} (hf : ContinuousOn f (closedBall p R))
    {g : X → ℝ} (hg : Continuous g) (hi : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x)
    {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ z ∈ closedBall p R, f z ≤ A * (Divergence.weight (c := d) k j z * g ((d j).symm z))) :
    (∫ z in Metric.ball p R, f z) ≤ A * ∫ x, g x ∂μ := by
  have hw := (weight_continuous N j D hk hd hv).mono ht
  have hc := isCompact_closedBall p R
  have he := hw.mul (hg.comp_continuousOn ((d j).continuousOn_symm.mono ht))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (s := (d j).symm '' Metric.ball p R) hi (Eventually.of_forall hg₀)) hA)
  rw [ball_integral N j D hk hd hv hR ht hg,← integral_const_mul]
  exact setIntegral_mono_on ((hf.integrableOn_compact hc).mono_set ball_subset_closedBall)
    (((continuousOn_const.mul he).integrableOn_compact hc).mono_set ball_subset_closedBall)
    measurableSet_ball (fun z hz => ha z (ball_subset_closedBall hz))

include hk hd hv in
/-- The two components of the graph norm bound the local derivative
and value in a real chart, uniformly in the smooth test. -/
theorem ball_graph_bound (hn : 1 ≤ n) {p : Box r} {R : ℝ} (hR : 0 < R)
    (ht : closedBall p R ⊆ (d j).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : smoothTests (H n) X,
      (∫ z in Metric.ball p R, ‖fderiv ℝ (u.val ∘ (d j).symm) z‖ ^ 2) ≤ B * ‖F.grad u‖ ^ 2 ∧
      (∫ z in Metric.ball p R, (u.val ((d j).symm z)) ^ 2) ≤ B * ‖testInclusion μ u‖ ^ 2 := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have hc := isCompact_closedBall p R
  obtain ⟨A,hA,ha⟩ := derivative_bound N j D hk hd hv hn hc ht
  let w := Divergence.weight (c := d) k j
  have hw : ContinuousOn w (closedBall p R) := (weight_continuous N j D hk hd hv).mono ht
  obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn ⟨p,mem_closedBall_self hR.le⟩ hw
  have hq' : 0 < w q := by
    have hh := N.volume_pos D (by simpa [H] using hd) continuous_id hk hv j q (ht hq)
    rwa [show Module.finrank ℂ (H n) = n by simp [H]] at hh
  refine ⟨max A (w q)⁻¹,hA.trans (le_max_left _ _),fun u => ?_⟩
  have hu (z) (hz : z ∈ closedBall p R) : ContDiffAt ℝ ∞ (u.val ∘ (d j).symm) z :=
    ((u.val.contMDiff _).comp z ((OnOpen.inverse_smooth N j).contMDiffAt
      ((d j).open_target.mem_nhds (ht hz)))).contDiffAt
  constructor
  · have he : ‖F.grad u‖ ^ 2 = ∫ x, energySq k u x ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [F.grad_ae u] with x hx
      rw [hx,F.pairing,energySq,← real_inner_self_eq_norm_sq,MetricFrame.energy m hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    rw [he]
    exact chart_integral_bound N j D hk hd hv hR ht
      (fun z hz => (((hu z hz).continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt)
      (energy_continuous N D hk hd hv hn u) (energy_integrable N D hk hd hv hn u)
      (fun _ => sq_nonneg _) hA (ha u)
  · have he : ‖testInclusion μ u‖ ^ 2 = ∫ x, u.val x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply MeasureTheory.integral_congr_ae
      have h : ⇑(testInclusion μ u) =ᵐ[μ] (u.val : X → ℝ) := (test_memLp μ u).coeFn_toLp
      filter_upwards [h] with x hx
      rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [he]
    apply chart_integral_bound N j D hk hd hv hR ht
      (fun z hz => ((hu z hz).continuousAt.pow 2).continuousWithinAt)
      (u.val.contMDiff.continuous.pow 2) (test_memLp μ u).integrable_sq
      (fun _ => sq_nonneg _) (inv_pos.mpr hq').le
    intro z hz
    exact (le_inv_mul_iff₀ hq').mpr (mul_le_mul_of_nonneg_right (hmin hz) (sq_nonneg _))

end DivisorNeighborhoods.Trace.Tensor
