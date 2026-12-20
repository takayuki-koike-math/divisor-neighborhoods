module

public import Bridges.TraceLaplacianProofV7

/-!
# Interior regularity for the sublevel solutions and the trace argument

This local use of ANNS I.8.40 takes the distributional equation only on
the test window. The ambient function need not have zero boundary values
on that window.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler MeasureTheory ANNS.ChapterIII ComplexTangent
open ComplexGeometry (Atlas)
open scoped Topology InnerProductSpace Manifold ContDiff NNReal ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}

open ANNS.EllipticLocal ANNS.CoordinatePDE MetricFrame

namespace EllipticChart
variable {Ω : TopologicalSpace.Opens X} {A : Atlas Ω} {h : A.Pure n}
    {x : Ω} (D : EllipticChart μ Ω h m x)

include D in
private theorem zero_duality (a : Lp ℝ 2 μ)
    (ha : ∀ v ∈ testsIn (H n) (Ω : Set X), ⟪a,laplaceTest m v⟫_ℝ = 0) :
    SolvesByDuality D.W D.op (fun _ => testPair (D.read a)) (fun _ _ => 0) := by
  intro K hK hk ψ hψ hs
  simp only [Fintype.sum_unique]
  change testPair (D.read a) (runSystem D.op ψ 0) = testPair (fun _ => 0) (ψ 0)
  obtain ⟨v,w,hv,hw,he⟩ := D.on_tests ψ (hψ 0) (hk.of_isClosed_subset
    (isClosed_tsupport _) (hs 0)) ((hs 0).trans hK)
  have aux (t : smoothTests (H n) X) (ht : t ∈ testsIn (H n) D.V) :
      ∀ y ∉ D.V, laplacian m t y = 0 := by
    intro y hy
    have hs' : y ∉ tsupport (t.val : X → ℝ) := fun h => hy (ht h)
    exact lap_constant m (notMem_tsupport_iff_eventuallyEq.mp hs')
  have ht : tsupport (runSystem D.op ψ 0) ⊆ D.W := (run_support _ hk.isClosed hs 0).trans hK
  rw [D.read_pair a _ _ (laplaceTest_ae v) (laplaceTest_ae w)
      (fun y hy => ⟨aux v hv y hy,aux w hw y hy⟩) _
      (fun z hz => image_eq_zero_of_notMem_tsupport (mt (@ht z) hz)) (fun z hz => (he z hz).2),
    ha v (fun _ h => D.inside (hv h)),ha w (fun _ h => D.inside (hw h))]
  simp [testPair]

include D in
private theorem harmonic_rep (a : Lp ℝ 2 μ)
    (ha : ∀ v ∈ testsIn (H n) (Ω : Set X), ⟪a,laplaceTest m v⟫_ℝ = 0) :
    ∃ (W : Set (Chart (2*n))) (f : Chart (2*n) → ℝ), IsOpen W ∧ D.coord x.val ∈ W ∧
      ContDiff ℝ ∞ f ∧ ∀ᵐ y ∂μ.restrict D.V, D.coord y ∈ W → a y = f (D.coord y) := by
  let := h.charted
  obtain ⟨W,hw,hx,v,hv,he⟩ := smooth_L2_of_duality D.openW D.center (by decide : 0 < 2)
    D.elliptic D.regular (u := fun _ => D.read a) (g := fun _ _ => 0)
    (fun _ => contDiffOn_const) (D.zero_duality a ha)
  let f := fun z => (v 0 z).re
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp (hv 0)
  have ht : ∀ᵐ y ∂μ.restrict D.V, D.coord y ∈ W → a y = f (D.coord y) := by
    rw [D.volume_eq]
    apply (ae_map_iff D.point_meas.aemeasurable
      ((D.coord_meas hw.measurableSet).imp (measurableSet_eq_fun
        (Lp.stronglyMeasurable a).measurable (hf.continuous.measurable.comp D.coord_meas)))).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_of_ae (s := D.W) (he 0),D.read_ae a,
      ae_restrict_mem D.openW.measurableSet] with z hz heq hz'
    rw [Function.comp_apply,D.right z hz']
    intro hW
    exact congrArg Complex.re (heq.symm.trans (hz hW))
  exact ⟨W,f,hw,hx,hf,ht⟩

include D in
/-- A scalar distributionally harmonic on an open window agrees almost
everywhere near the center with a function continuous at that center. -/
theorem continuous_harmonic (a : Lp ℝ 2 μ)
    (ha : ∀ v ∈ testsIn (H n) (Ω : Set X), ⟪a,laplaceTest m v⟫_ℝ = 0) :
    ∃ (U : Set X) (g : X → ℝ), U ∈ 𝓝 x.val ∧ ContinuousAt g x.val ∧
      ∀ᵐ y ∂μ, y ∈ U → a y = g y := by
  let := h.charted
  obtain ⟨W,f,hw,hx,hf,ht⟩ := D.harmonic_rep a ha
  have hc : ContinuousAt D.coord x.val := by
    unfold ContinuousAt
    rw [← Ω.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x,tendsto_map'_iff]
    exact D.coord_smooth.continuousOn.continuousAt
      ((D.openV.preimage continuous_subtypeVal).mem_nhds D.mem)
  refine ⟨D.V ∩ D.coord ⁻¹' W,f ∘ D.coord,inter_mem (D.openV.mem_nhds D.mem)
    (hc.preimage_mem_nhds (hw.mem_nhds hx)), hf.continuous.continuousAt.comp hc,?_⟩
  filter_upwards [(ae_restrict_iff' D.openV.measurableSet).mp ht] with y hy
  exact fun h => hy h.1 h.2

variable [IsManifold 𝓘(ℂ,H n) ∞ X]

/-- In the restricted complex atlas the representative is smooth
on an ambient open neighborhood of the center. -/
theorem smooth_harmonic (D : EllipticChart μ Ω (OnOpen.pure n Ω) m x)
    (a : Lp ℝ 2 μ) (ha : ∀ v ∈ testsIn (H n) (Ω : Set X), ⟪a,laplaceTest m v⟫_ℝ = 0) :
    ∃ (V : Set X) (g : X → ℝ), IsOpen V ∧ x.val ∈ V ∧ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g V ∧
      ∀ᵐ y ∂μ, y ∈ V → a y = g y := by
  obtain ⟨W,f,hw,hx,hf,ht⟩ := D.harmonic_rep a ha
  have hc : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,Chart (2*n)) ∞ D.coord D.V := by
    intro y hy
    let z : Ω := ⟨y,D.inside hy⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := z) (f := D.coord)).mp
    rw [contMDiffAt_iff]
    let := (OnOpen.pure n Ω).charted
    have hZ : z ∈ Subtype.val ⁻¹' D.V := hy
    have hg := D.coord_smooth.contMDiffAt ((D.openV.preimage continuous_subtypeVal).mem_nhds hZ)
    rw [contMDiffAt_iff] at hg
    exact hg
  refine ⟨D.V ∩ D.coord ⁻¹' W,f ∘ D.coord,hc.continuousOn.isOpen_inter_preimage D.openV hw,
    ⟨D.mem,hx⟩,hf.contMDiff.comp_contMDiffOn (hc.mono inter_subset_left),?_⟩
  filter_upwards [(ae_restrict_iff' D.openV.measurableSet).mp ht] with y hy
  exact fun h => hy h.1 h.2

end EllipticChart
end DivisorNeighborhoods.Trace
