module

public import Bridges.TraceGTEnergyV7
public import Bridges.TraceFrontierSmoothV7

/-!
# Test sequences for the boundary problem in Lemma 2.3

Choose a single sequence from the Dirichlet graph. Its pullbacks to
a boundary chart are Cauchy in both components of the local H¹ norm.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open Set Filter Kahler MeasureTheory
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

private theorem norm_sq_difference_limit {E : Type*} [NormedAddCommGroup E]
    (B : ℝ) {f : ℕ → E} {x : E} (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun q : ℕ × ℕ => B * ‖f q.1 - f q.2‖ ^ 2) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  have h₁ : Tendsto (fun q : ℕ × ℕ => f q.1) (atTop ×ˢ atTop) (𝓝 x) := h.comp tendsto_fst
  have h₂ : Tendsto (fun q : ℕ × ℕ => f q.2) (atTop ×ˢ atTop) (𝓝 x) := h.comp tendsto_snd
  simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using
    (((h₁.sub h₂).norm.pow 2).const_mul B)

include hk hd hv in
/-- The approximating tests can be chosen with almost everywhere convergence
in X and simultaneous local convergence estimates on the coordinate ball. -/
theorem ball_graph_sequence (hn : 1 ≤ n) {p : Box r} {R : ℝ} (hR : 0 < R)
    (ht : closedBall p R ⊆ (d j).target)
    {S : Set X} {w : Lp ℝ 2 μ × Lp Z 2 μ} (hw : w ∈ dirichletGraph μ F.grad S) :
    ∃ t : ℕ → smoothTests (H n) X, (∀ a, t a ∈ testsIn (H n) S) ∧
      Tendsto (fun a => testInclusion μ (t a)) atTop (𝓝 w.1) ∧
      (∀ᵐ y ∂μ, Tendsto (fun a => (t a).val y) atTop (𝓝 (w.1 y))) ∧
      let v := fun a => (t a).val ∘ (d j).symm
      Tendsto (fun q : ℕ × ℕ => ∫ z in Metric.ball p R, (v q.1 z - v q.2 z)^2) atTop (𝓝 0) ∧
      Tendsto (fun q : ℕ × ℕ => ∫ z in Metric.ball p R,
        ‖fderiv ℝ (v q.1 - v q.2) z‖^2) atTop (𝓝 0) := by
  change w ∈ closure (((testsIn (H n) S).map ((testInclusion μ).prod F.grad) :
    Submodule ℝ _) : Set _) at hw
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hw
  have he (a : ℕ) : ∃ b ∈ testsIn (H n) S, (testInclusion μ b,F.grad b) = u a := hu a
  choose b hb heq using he
  have hb' : Tendsto (fun a => (testInclusion μ (b a),F.grad (b a))) atTop (𝓝 w) :=
    hl.congr' (Eventually.of_forall fun a => (heq a).symm)
  have hval : Tendsto (fun a => testInclusion μ (b a)) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hb'
  have hgrad : Tendsto (fun a => F.grad (b a)) atTop (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp hb'
  obtain ⟨s,hs,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  let t := fun a => b (s a)
  refine ⟨t,fun a => hb _,hval.comp hs.tendsto_atTop,?_,?_⟩
  · have ht' : ∀ a, ⇑(testInclusion μ (t a)) =ᵐ[μ] ((t a).val : X → ℝ) :=
      fun a => (test_memLp μ (t a)).coeFn_toLp
    filter_upwards [hae,ae_all_iff.mpr ht'] with y hy he'
    exact hy.congr' (Eventually.of_forall fun a => he' a)
  obtain ⟨B,_,hB⟩ := ball_graph_bound F N j D hk hd hv hn hR ht
  constructor
  · refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
      (norm_sq_difference_limit B (hval.comp hs.tendsto_atTop))
    intro q
    have h := (hB (t q.1 - t q.2)).2
    rw [map_sub] at h
    exact h
  · refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
      (norm_sq_difference_limit B (hgrad.comp hs.tendsto_atTop))
    intro q
    have h := (hB (t q.1 - t q.2)).1
    rw [map_sub] at h
    exact h

end DivisorNeighborhoods.Trace.Tensor
