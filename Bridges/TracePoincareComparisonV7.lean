module

public import Bridges.TracePoincareMetricV7
public import Bridges.TracePoincareBall

/-!
# The local Poincaré estimate with the Kähler volume

The Euclidean estimate controls oscillation around a constant. A lower
bound on the energy matrix and an upper bound on the density on the same
closed ball compare the two sides with the integrals on the manifold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Poincare
open Set Filter Kahler Exterior MeasureTheory
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff InnerProductSpace NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

local notation "Box" => ANNS.BoxFormStokes.Model
open MetricFrame Divergence

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    {k : Kahler.Background (H n) X} (l : I)
variable [IsManifold 𝓘(ℂ,H n) ∞ X] [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (C : OrientedCover c)
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H n)) C continuous_id hk hd hv)

open _root_.Metric

include hk hd hv in
theorem energy_eq (hn : 1 ≤ n) (u : smoothTests (H n) X) (x : X) :
    energySq k u x = (4 * Real.pi / (n-1).factorial) *
        (modelX).coeff ((modelX).D.d ((modelX).lift u.val) *
          ((modelX).D.dc ((modelX).lift u.val) * (modelX).Ω ^ (n-1))) x := by
  rw [energySq,← real_inner_self_eq_norm_sq]
  exact MetricFrame.energy modelX hn u u x

include hk hd hv in
theorem energy_integrable (hn : 1 ≤ n) (u : smoothTests (H n) X) :
    Integrable (energySq k u) μ := by
  obtain ⟨F,_⟩ := MetricFrame.exists_frame modelX hn
  apply (L2.integrable_inner (𝕜 := ℝ) (F.grad u) (F.grad u)).congr
  filter_upwards [F.grad_ae u] with x hx
  rw [hx,F.pairing,energy_eq N C hk hd hv hn]

include hk hd hv in
theorem energy_continuous (hn : 1 ≤ n) (u : smoothTests (H n) X) :
    Continuous (energySq k u) := by
  have he := funext (energy_eq N C hk hd hv hn u)
  rw [he]
  exact continuous_const.mul ((modelX).continuous _)

omit [IsManifold 𝓘(ℝ, Box r) ∞ X] [BorelSpace X] [SigmaCompactSpace X] [IsFiniteMeasureOnCompacts μ] in
include hk hd hv in
theorem weight_continuous : ContinuousOn (weight (c := c) k l) (c l).target := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  apply (OnOpen.density_smooth N C hk hd hv l).continuousOn.congr
  intro z hz
  exact (congrArg Complex.re (OnOpen.density_spec N C hk hd hv l hz).2).symm

include hk hd hv in
theorem ball_estimate (hn : 1 ≤ n) {p : Box r} {R : ℝ} (hR : 0 < R)
    (ht : closedBall p R ⊆ (c l).target) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : smoothTests (H n) X, ∃ a : ℝ,
      (∫ z in Metric.ball p R, weight (c := c) k l z * (u.val ((c l).symm z) - a)^2) ≤
        D * ∫ z in Metric.ball p R, weight (c := c) k l z * energySq k u ((c l).symm z) := by
  let w := weight (c := c) k l
  have hc := isCompact_closedBall p R
  have hw : ContinuousOn w (closedBall p R) := (weight_continuous N l C hk hd hv).mono ht
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hw
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM p (mem_closedBall_self hR.le))
  obtain ⟨B,hB,hb⟩ := derivative_bound N l C hk hd hv hn hc ht
  obtain ⟨A,hA,ha⟩ := centered_ball p hR
  refine ⟨M * (A * B),by positivity,fun u => ?_⟩
  let f := u.val ∘ (c l).symm
  have hf (z) (hz : z ∈ closedBall p R) : ContDiffAt ℝ ∞ f z :=
    ((u.val.contMDiff _).comp z ((OnOpen.inverse_smooth N l).contMDiffAt
      ((c l).open_target.mem_nhds (ht hz)))).contDiffAt
  obtain ⟨a,h⟩ := ha f hf
  let g := fun z => (f z - a)^2
  let E := fun z => w z * energySq k u ((c l).symm z)
  have hg : ContinuousOn g (closedBall p R) :=
    fun z hz => (((hf z hz).continuousAt.sub continuousAt_const).pow 2).continuousWithinAt
  have hE : ContinuousOn E (closedBall p R) := hw.mul
    ((energy_continuous N C hk hd hv hn u).comp_continuousOn ((c l).continuousOn_symm.mono ht))
  have hdv : ContinuousOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (closedBall p R) :=
    fun z hz => (((hf z hz).continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt
  have hi {F : Box r → ℝ} (hh : ContinuousOn F (closedBall p R)) :
      IntegrableOn F (Metric.ball p R) volume :=
    (hh.integrableOn_compact hc).mono_set ball_subset_closedBall
  have hj : (∫ z in Metric.ball p R, ‖fderiv ℝ f z‖ ^ 2) ≤ B * ∫ z in Metric.ball p R, E z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hi hdv) (hi (continuousOn_const.mul hE))
      measurableSet_ball (fun z hz => hb u z (ball_subset_closedBall hz))
  refine ⟨a,?_⟩
  calc
    _ ≤ ∫ z in Metric.ball p R, M * g z := by
      apply setIntegral_mono_on (hi (hw.mul hg)) (hi (continuousOn_const.mul hg)) measurableSet_ball
      intro z hz
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM z (ball_subset_closedBall hz)))
        (sq_nonneg _)
    _ = M * ∫ z in Metric.ball p R, g z := integral_const_mul _ _
    _ ≤ M * (A * (B * ∫ z in Metric.ball p R, E z)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hj hA)) hm
    _ = _ := by rw [← mul_assoc A,← mul_assoc M]

end DivisorNeighborhoods.Trace.Poincare
