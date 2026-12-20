module

public import Bridges.TracePoincareMeasureV7
public import Bridges.TracePoincareComparisonV7
public import Bridges.TracePoincareGlobalV7

/-!
# Poincaré on the smooth auxiliary domains of v7 Lemma 2.1

Work with the zero extensions of the test functions. The complement of
the compact closure supplies a nonempty open set where all tests vanish.
The connectedness of X is the one assumed in Theorem 1.1.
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

include hk hd hv in
theorem local_estimate (hn : 1 ≤ n) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ U < ⊤ ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ u : smoothTests (H n) X, ∃ a : ℝ,
        (∫ y in U, (u.val y - a)^2 ∂μ) ≤ D * ∫ y, energySq k u y ∂μ := by
  obtain ⟨j,hx⟩ := C.covers x
  let e := c j
  let p := e x
  obtain ⟨R,hR,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let U := e.symm '' Metric.ball p R
  have hc := (isCompact_closedBall p R).image_of_continuousOn (e.continuousOn_symm.mono ht)
  have ho : IsOpen U := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans ht)
  obtain ⟨D,hD,h⟩ := ball_estimate N j C hk hd hv hn hR ht
  refine ⟨U,ho,⟨p,Metric.mem_ball_self hR,e.left_inv hx⟩,
    lt_of_le_of_lt (measure_mono (image_mono Metric.ball_subset_closedBall))
      hc.measure_lt_top,D,hD,fun u => ?_⟩
  obtain ⟨a,ha⟩ := h u
  have hf : Continuous (fun y => (u.val y - a)^2) :=
    (u.val.contMDiff.continuous.sub continuous_const).pow 2
  have he := energy_continuous N C hk hd hv hn u
  refine ⟨a,?_⟩
  rw [← ball_integral N j C hk hd hv hR ht he] at ha
  rw [ball_integral N j C hk hd hv hR ht hf]
  exact ha.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (energy_integrable N C hk hd hv hn u)
      (Eventually.of_forall fun _ => sq_nonneg _)) hD)

variable [ConnectedSpace X]

/-- The Poincaré input used to pass from tests to the Dirichlet graph. -/
theorem energy_poincare (hn : 1 ≤ n) : MetricFrame.EnergyPoincare modelX := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : μ.IsOpenPosMeasure := PL.Patch.positive_volume k C N hk (by simpa using hd) hv
  intro V hV
  let T := ↥(testsIn (H n) V)
  let f := fun u : T => (u.val.val : X → ℝ)
  let E := fun u : T => ∫ y, energySq k u.val y ∂μ
  have hz (u : T) (x) (hx : x ∉ closure V) : f u x = 0 := by
    by_contra hh
    exact hx (subset_closure (u.property (subset_tsupport _ hh)))
  obtain ⟨D,hD,h⟩ := global_bound μ f E
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun u => u.val.val.contMDiff.continuous)
    (fun u => (test_memLp μ u.val).integrable_sq)
    (closure V) hV.2.2.1 hV.2.2.2.1 hz (by
      intro x
      obtain ⟨U,ho,hx,hm,D,hD,hu⟩ := local_estimate N C hk hd hv hn x
      exact ⟨U,ho,hx,hm,D,hD,fun u => hu u.val⟩)
  refine ⟨Real.sqrt D,fun u hu => ?_⟩
  have he : ‖testInclusion μ u‖ ^ 2 = ∫ x, u.val x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    have ha : ⇑(testInclusion μ u) =ᵐ[μ] (u.val : X → ℝ) := (test_memLp μ u).coeFn_toLp
    filter_upwards [ha] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hl := Real.sqrt_le_sqrt (he.le.trans (h ⟨u,hu⟩))
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hD] at hl
  change ‖testInclusion μ u‖ ≤ Real.sqrt D * Real.sqrt (∫ x, energySq k u x ∂μ) at hl
  simp_rw [energy_eq N C hk hd hv hn] at hl
  exact hl

end DivisorNeighborhoods.Trace.Poincare
