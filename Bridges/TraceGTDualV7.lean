module

public import Bridges.TracePoincareComparisonV7
public import Bridges.TracePoincareMeasureV7
public import Bridges.TraceFrontierSmoothV7

/-!
# Weak equation in a flattened boundary chart of Lemma 2.3

Lift a test supported on the open side of the chart. The metric
Laplacian is independent of the real atlas used to read its coefficients.
Test the Dirichlet equation before passing to the scalar limit.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open Set Filter Kahler MeasureTheory ANNS.ChapterIII ComplexTangent
open ANNS.OrientedAtlasIntegral MetricFrame
open scoped Topology InnerProductSpace Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X] [T2Space X]
    {J : Type} {d : J → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) d (id : X → X)) (j : J)

include N in
private theorem lift_ball_test {p : Box r} {R : ℝ} (ht : Metric.closedBall p R ⊆ (d j).target)
    (φ : Box r → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Metric.ball p R)
    (hc : HasCompactSupport φ) :
    ∃ v : smoothTests (H n) X, tsupport (v.val : X → ℝ) ⊆ (d j).symm '' tsupport φ ∧
      EqOn (v.val ∘ (d j).symm) φ (d j).target := by
  have hT : tsupport φ ⊆ (d j).target := hs.trans (Metric.ball_subset_closedBall.trans ht)
  let K := (d j).symm '' tsupport φ
  have hK : IsCompact K := hc.image_of_continuousOn ((d j).continuousOn_symm.mono hT)
  have hV : K ⊆ (d j).source := image_subset_iff.mpr fun z hz => (d j).map_target (hT hz)
  let f := (d j).source.indicator (φ ∘ d j)
  have hsub : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_cases h : y ∈ (d j).source
    · refine ⟨d j y,subset_tsupport φ ?_,(d j).left_inv h⟩
      intro he
      apply hy
      exact (indicator_of_mem h (φ ∘ d j)).trans he
    · exact False.elim (hy (indicator_of_notMem h _))
  have hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f := by
    intro y
    by_cases h : y ∈ (d j).source
    · have h' := hφ.contMDiff.comp_contMDiffOn (OnOpen.coord_smooth N j)
      apply (h'.contMDiffAt ((d j).open_source.mem_nhds h)).congr_of_eventuallyEq
      filter_upwards [(d j).open_source.mem_nhds h] with z hz
      exact indicator_of_mem hz _
    · have h' : y ∉ tsupport f := fun hy => h (hV (hsub hy))
      exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h')
  refine ⟨⟨⟨f,hf⟩,hK.of_isClosed_subset (isClosed_tsupport _) hsub⟩,hsub,?_⟩
  intro z hz
  change (d j).source.indicator (φ ∘ d j) ((d j).symm z) = φ z
  rw [indicator_of_mem ((d j).map_target hz),Function.comp_apply,(d j).right_inv hz]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)} {C : OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- In the chart selected for the regular level, the scalar Dirichlet
approximants satisfy the divergence equation in the limit on interior
tests. The load is multiplied by the density in this same chart. -/
theorem ball_duality (F : MetricFrame m Z) (N : Kahler.Domain (H n) d (id : X → X)) (j : J)
    (D : OrientedCover d) (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1)
    (hv : N.HasVolume D k μ) (hn : 1 ≤ n)
    {p : Box r} {R : ℝ} (hR : 0 < R) (ht : Metric.closedBall p R ⊆ (d j).target)
    {S : Set X} (ho : IsOpen S) {i : Fin (r+1)}
    (hside : ∀ z ∈ Metric.ball p R, (d j).symm z ∈ S ↔ 0 < z i)
    {b : Lp ℝ 2 μ} {w : Lp ℝ 2 μ × Lp Z 2 μ}
    (hb : WeakPoisson (dirichletGraph μ F.grad S) b w)
    {g : X → ℝ} (hg : Continuous g) (he : ∀ᵐ x ∂μ, x ∈ S → b x = g x)
    (t : ℕ → smoothTests (H n) X)
    (hlim : Tendsto (fun a => testInclusion μ (t a)) atTop (𝓝 w.1))
    (φ : Box r → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Metric.ball p R ∩ {z | 0 < z i}) (hc : HasCompactSupport φ) :
    Tendsto (fun a => ∫ z in Metric.ball p R, (t a).val ((d j).symm z) *
      Divergence.realOp (Divergence.matrix N k j) φ z) atTop
      (𝓝 (∫ z in Metric.ball p R,
        (Divergence.weight (c := d) k j z * g ((d j).symm z)) * φ z)) := by
  obtain ⟨v,hvφ,heq⟩ := lift_ball_test N j ht φ hφ (hs.trans inter_subset_left) hc
  have hvS : tsupport (v.val : X → ℝ) ⊆ S := by
    apply hvφ.trans
    rintro _ ⟨z,hz,rfl⟩
    exact (hside z (hs hz).1).mpr (hs hz).2
  have hvB : tsupport (v.val : X → ℝ) ⊆ (d j).symm '' Metric.ball p R :=
    hvφ.trans (image_mono (hs.trans inter_subset_left))
  have happly : Metric.ball p R ⊆ (d j).target := Metric.ball_subset_closedBall.trans ht
  have hleft (u : smoothTests (H n) X) :
      ⟪testInclusion μ u,laplaceTest m v⟫_ℝ =
        ∫ z in Metric.ball p R, u.val ((d j).symm z) *
          Divergence.realOp (Divergence.matrix N k j) φ z := by
    have hz (x : X) (hx : x ∉ (d j).symm '' Metric.ball p R) :
        u.val x * laplacian m v x = 0 := by
      rw [lap_constant m (u := v) (notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport (v.val : X → ℝ) from fun h => hx (hvB h))),mul_zero]
    rw [L2.inner_def]
    calc
      _ = ∫ x, u.val x * laplacian m v x ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [(test_memLp μ u).coeFn_toLp,laplaceTest_ae (m := m) v] with x hu hx
        change ⟪(test_memLp μ u).toLp _ x,laplaceTest m v x⟫_ℝ = _
        rw [Real.inner_apply,hu,hx]
      _ = _ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
          Poincare.ball_integral N j D hk hd hv hR ht (f := fun x => u.val x * laplacian m v x)
            (u.val.contMDiff.continuous.mul (lap_continuous m v))]
        apply setIntegral_congr_fun measurableSet_ball
        intro z hz'
        dsimp only
        have hzT := happly hz'
        let m' := N.model (b := LinearEquiv.refl ℂ (H n)) D continuous_id hk hd hv
        have hL : laplacian m' v ((d j).symm z) = laplacian m v ((d j).symm z) :=
          (laplace_coefficient m' hn v.val.contMDiff _).trans
            (laplace_coefficient m hn v.val.contMDiff _).symm
        rw [← Divergence.realOp_congr _ (d j).open_target heq hzT,
          Divergence.laplacian_eq N j D hk hd hv hn v hzT,hL,mul_left_comm]
  have hright : ⟪b,testInclusion μ v⟫_ℝ = ∫ z in Metric.ball p R,
      (Divergence.weight (c := d) k j z * g ((d j).symm z)) * φ z := by
    have hz (x : X) (hx : x ∉ (d j).symm '' Metric.ball p R) :
        g x * v.val x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hvB h)),mul_zero]
    rw [L2.inner_def]
    calc
      _ = ∫ x, g x * v.val x ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [he,(test_memLp μ v).coeFn_toLp] with x hh hx
        change ⟪b x,(test_memLp μ v).toLp _ x⟫_ℝ = _
        rw [Real.inner_apply,hx]
        by_cases h : x ∈ S
        · rw [hh h]
        · have hzero : v.val x = 0 := by
            by_contra h'
            exact h (hvS (subset_tsupport _ h'))
          rw [hzero,mul_zero,mul_zero]
      _ = _ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
          Poincare.ball_integral N j D hk hd hv hR ht (f := fun x => g x * v.val x)
            (hg.mul v.val.contMDiff.continuous)]
        apply setIntegral_congr_fun measurableSet_ball
        intro z hz'
        dsimp only
        have he' : v.val ((d j).symm z) = φ z := heq (happly hz')
        rw [he',mul_assoc]
  have h := hlim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := laplaceTest m v))
  rw [F.weak_laplace (Ω := ⟨S,ho⟩) hb v hvS,hright] at h
  exact h.congr' (Eventually.of_forall fun a => hleft (t a))

end DivisorNeighborhoods.Trace.Tensor
