module

public import Bridges.TraceBoundsV7
public import Bridges.TraceTransportV7
public import ANNS.ChapterI.EllipticForcedWindow

/-!
# Interior regularity in Lemma 2.1

Pass Green's formula to the zero-extended Dirichlet graph. In a real chart
the density multiplies both sides of the dual equation. The local L² case
of ANNS I.8.40 then supplies a smooth representative around the given point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler MeasureTheory ANNS.ChapterIII ComplexTangent
open ComplexGeometry (Atlas)
open scoped Topology InnerProductSpace Manifold ContDiff NNReal ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

section Interior
variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (Ω : TopologicalSpace.Opens X) {A : Atlas Ω} (h : A.Pure n)
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Local conclusion of the interior regularity theorem cited in
Lemma 2.1. Neither a global choice of values nor consistency of
representatives on overlaps is requested. -/
def LocalInteriorRegularity (S : Submodule ℝ (Lp ℝ 2 μ × B)) : Prop :=
  letI := h.charted
  ∀ b, (∃ f, SmoothRepresentative μ Ω h b f) →
    ∀ u, WeakPoisson S b u → ∀ x : Ω, ∃ (U : Set Ω) (g : Ω → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g U ∧
      ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, (⟨y,hy⟩ : Ω) ∈ U → u.1 y = g ⟨y,hy⟩

end Interior

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (Ω : TopologicalSpace.Opens X) {A : Atlas Ω} (h : A.Pure n)
    [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}

namespace MetricFrame
variable {μ Ω} (F : MetricFrame m Z)

def laplaceTest (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))
    (v : smoothTests (H n) X) : Lp ℝ 2 μ :=
  ((lap_continuous m v).memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (lap_compact m v)).toLp _

theorem laplaceTest_ae (v : smoothTests (H n) X) :
    ⇑(laplaceTest m v) =ᵐ[μ] laplacian m v :=
  ((lap_continuous m v).memLp_of_hasCompactSupport (μ := μ) (p := 2)
    (lap_compact m v)).coeFn_toLp

theorem green_graph {u : Lp ℝ 2 μ × Lp Z 2 μ}
    (hu : u ∈ dirichletGraph μ F.grad Ω) (v : smoothTests (H n) X) :
    ⟪u.2,F.grad v⟫_ℝ = -⟪u.1,laplaceTest m v⟫_ℝ := by
  suffices (dirichletGraph μ F.grad Ω : Set (Lp ℝ 2 μ × Lp Z 2 μ)) ⊆
      {a | ⟪a.2,F.grad v⟫_ℝ = -⟪a.1,laplaceTest m v⟫_ℝ} from this hu
  apply closure_minimal _ (isClosed_eq (continuous_snd.inner continuous_const)
    ((continuous_fst.inner continuous_const).neg))
  rintro _ ⟨w,_,rfl⟩
  change ⟪F.grad w,F.grad v⟫_ℝ = -⟪testInclusion μ w,laplaceTest m v⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((F.green v w).trans ?_)
  · apply integral_congr_ae
    filter_upwards [F.grad_ae v,F.grad_ae w] with x hv hw
    rw [hw,hv]
  · congr 1
    apply integral_congr_ae
    filter_upwards [laplaceTest_ae (m := m) v,(test_memLp μ w).coeFn_toLp] with x hv hw
    change _ = ⟪(test_memLp μ w).toLp _ x,laplaceTest m v x⟫_ℝ
    rw [Real.inner_apply,hv,hw,mul_comm]

theorem weak_laplace {u : Lp ℝ 2 μ × Lp Z 2 μ} {b : Lp ℝ 2 μ}
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) b u)
    (v : smoothTests (H n) X) (hv : v ∈ testsIn (H n) Ω) :
    ⟪u.1,laplaceTest m v⟫_ℝ = ⟪b,testInclusion μ v⟫_ℝ := by
  have he := hu.2 (testInclusion μ v,F.grad v) (subset_closure
    (show _ ∈ (testsIn (H n) Ω).map ((testInclusion μ).prod F.grad) from ⟨_,hv,rfl⟩))
  exact neg_injective ((F.green_graph hu.1 v).symm.trans he)

end MetricFrame

open ANNS.EllipticLocal ANNS.CoordinatePDE MetricFrame

/-- Real coordinates on a small open subset of the domain. The coefficient
array represents the volume density times the metric Laplacian on tests,
using real and imaginary parts of a compactly supported chart function. -/
structure EllipticChart
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))) (x : Ω) where
  V : Set X
  W : Set (Chart (2*n))
  openV : IsOpen V
  openW : IsOpen W
  inside : V ⊆ Ω
  mem : x.val ∈ V
  coord : X → Chart (2*n)
  point : Chart (2*n) → Ω
  center : coord x.val ∈ W
  right : ∀ z ∈ W, coord (point z).val = z
  coord_meas : Measurable coord
  point_meas : Measurable (fun z => (point z).val)
  coord_smooth : letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,Chart (2*n)) ∞
      (fun y : Ω => coord y.val) (Subtype.val ⁻¹' V)
  point_smooth : letI := h.charted
    ContMDiffOn 𝓘(ℝ,Chart (2*n)) 𝓘(ℝ,H n) ∞ point W
  ρ : Chart (2*n) → ℝ≥0
  meas : Measurable ρ
  smooth : ContDiffOn ℝ ∞ (fun z => (ρ z : ℝ)) W
  lower : ∃ c : ℝ≥0, ∀ z ∈ W, 1 ≤ c * ρ z
  volume_eq : μ.restrict V = Measure.map (fun z => (point z).val)
    ((volume.restrict W).withDensity (fun z => (ρ z : ℝ≥0∞)))
  op : Coefficients (2*n) 1 2
  regular : SmoothCoefficients W op
  elliptic : EllipticAt op (coord x.val)
  on_tests : ∀ (ψ : Fin 1 → Chart (2*n) → ℂ),
    ContDiff ℝ ∞ (ψ 0) → HasCompactSupport (ψ 0) → tsupport (ψ 0) ⊆ W →
    ∃ v w : smoothTests (H n) X, v ∈ testsIn (H n) V ∧ w ∈ testsIn (H n) V ∧
      ∀ z ∈ W, ψ 0 z = (v.val (point z).val : ℂ) + Complex.I * w.val (point z).val ∧
        runSystem op ψ 0 z = (ρ z : ℝ) *
          ((laplacian m v (point z).val : ℂ) + Complex.I * laplacian m w (point z).val)

/-- No weak solutions occur in the coordinate hypotheses. -/
def LocalEllipticCharts
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))) : Prop :=
  ∀ x : Ω, Nonempty (EllipticChart μ Ω h m x)

namespace EllipticChart
variable {μ Ω h} {x : Ω} (D : EllipticChart μ Ω h m x)

abbrev chartMeasure :=
  (volume.restrict D.W).withDensity (fun z => (D.ρ z : ℝ≥0∞))

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem domination : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict D.W ≤ c • D.chartMeasure := by
  obtain ⟨c,hc⟩ := D.lower
  refine ⟨c,ENNReal.coe_ne_top,?_⟩
  have ho : (volume.restrict D.W).withDensity (fun _ => 1) = volume.restrict D.W := by
    rw [withDensity_const,one_smul]
  rw [chartMeasure,← withDensity_smul _ D.meas.coe_nnreal_ennreal]
  refine ho.symm.le.trans (withDensity_mono ?_)
  filter_upwards [ae_restrict_mem D.openW.measurableSet] with z hz
  change (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞) * (D.ρ z : ℝ≥0∞)
  exact_mod_cast hc z hz

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem pull_mem (u : Lp ℝ 2 μ) :
    MemLp (D.W.indicator (fun z => (u (D.point z).val : ℂ))) 2 volume := by
  apply (memLp_indicator_iff_restrict D.openW.measurableSet.nullMeasurableSet).mpr
  obtain ⟨c,hc,hb⟩ := D.domination
  apply MemLp.of_measure_le_smul hc hb
  have hh := (Lp.memLp u).restrict D.V
  rw [D.volume_eq] at hh
  exact (hh.comp_of_map D.point_meas.aemeasurable).ofReal

def read (u : Lp ℝ 2 μ) : L2Chart (2*n) := (D.pull_mem u).toLp _

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem read_ae (u : Lp ℝ 2 μ) :
    ∀ᵐ z ∂volume.restrict D.W, D.read u z = (u (D.point z).val : ℂ) := by
  filter_upwards [ae_restrict_mem D.openW.measurableSet,
      ae_restrict_of_ae (D.pull_mem u).coeFn_toLp] with z hz he
  exact he.trans (indicator_of_mem hz _)

omit [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
  [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
private theorem split_pair (u v w : Lp ℝ 2 μ) :
    (∫ y, (u y : ℂ) * ((v y : ℂ) + Complex.I * w y) ∂μ) =
      (⟪u,v⟫_ℝ : ℂ) + Complex.I * ⟪u,w⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal,← integral_complex_ofReal,
    ← integral_const_mul]
  erw [← integral_add ((L2.integrable_inner (𝕜 := ℝ) u v).ofReal)
      (((L2.integrable_inner (𝕜 := ℝ) u w).ofReal).const_mul Complex.I)]
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.inner_apply,Real.inner_apply]
  change _ = ((u y * v y : ℝ) : ℂ) + Complex.I * ((u y * w y : ℝ) : ℂ)
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  ring

omit [IsFiniteMeasureOnCompacts μ] in
/-- Transfer a complex chart test using the same density in the volume
law and in the coordinate expression for the Laplacian. -/
theorem read_pair (u v w : Lp ℝ 2 μ) {a b : X → ℝ}
    (hv : ⇑v =ᵐ[μ] a) (hw : ⇑w =ᵐ[μ] b)
    (hout : ∀ y ∉ D.V, a y = 0 ∧ b y = 0)
    (φ : Chart (2*n) → ℂ) (hs : ∀ z ∉ D.W, φ z = 0)
    (he : ∀ z ∈ D.W, φ z =
      (D.ρ z : ℝ) * ((a (D.point z).val : ℂ) + Complex.I * b (D.point z).val)) :
    testPair (D.read u) φ = (⟪u,v⟫_ℝ : ℂ) + Complex.I * ⟪u,w⟫_ℝ := by
  let f := fun y => (u y : ℂ) * ((v y : ℂ) + Complex.I * w y)
  have hf : Measurable f := by
    have hu := (Lp.stronglyMeasurable u).measurable
    have h₁ := (Lp.stronglyMeasurable v).measurable
    have h₂ := (Lp.stronglyMeasurable w).measurable
    unfold f
    fun_prop
  have hre : ∫ y in D.V, f y ∂μ = ∫ y, f y ∂μ := by
    rw [← integral_indicator D.openV.measurableSet]
    apply integral_congr_ae
    filter_upwards [hv,hw] with y hy hz
    by_cases h : y ∈ D.V
    · exact indicator_of_mem h _
    · simp [indicator_of_notMem h,f,hy,hz,(hout y h).1,(hout y h).2]
  have heq : ∀ᵐ z ∂volume.restrict D.W,
      v (D.point z).val = a (D.point z).val ∧ w (D.point z).val = b (D.point z).val := by
    have h' := ae_restrict_of_ae (s := D.V) (hv.and hw)
    rw [D.volume_eq] at h'
    obtain ⟨c,hc,hb⟩ := D.domination
    apply (Measure.absolutelyContinuous_of_le_smul hb).ae_le
    exact ae_of_ae_map D.point_meas.aemeasurable h'
  rw [← split_pair]
  change testPair (D.read u) φ = ∫ y, f y ∂μ
  rw [← hre,D.volume_eq,integral_map D.point_meas.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul D.meas,testPair]
  have hsub : ∫ z in D.W, conj (D.read u z) * φ z = ∫ z, conj (D.read u z) * φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hs z hz,mul_zero]
  rw [← hsub]
  apply integral_congr_ae
  filter_upwards [D.read_ae u,heq,ae_restrict_mem D.openW.measurableSet] with z hu hh hz
  simp only [f,hu,Complex.conj_ofReal,he z hz,hh.1,hh.2]
  rw [NNReal.smul_def,Complex.real_smul]
  ring

def rhs (g : Ω → ℝ) (z : Chart (2*n)) : ℂ := ↑((D.ρ z : ℝ) * g (D.point z))

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem rhs_smooth {g : Ω → ℝ} {b : Lp ℝ 2 μ} (hg : SmoothRepresentative μ Ω h b g) :
    ContDiffOn ℝ ∞ (D.rhs g) D.W := by
  let := h.charted
  have hs := contMDiffOn_iff_contDiffOn.mp (hg.1.comp_contMDiffOn D.point_smooth)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (D.smooth.mul hs)

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem rhs_pair {g : Ω → ℝ} {b : Lp ℝ 2 μ} (hg : SmoothRepresentative μ Ω h b g)
    (φ : Chart (2*n) → ℂ) (hs : tsupport φ ⊆ D.W) :
    testPair (D.rhs g) φ = testPair (D.read b) (fun z => (D.ρ z : ℝ) * φ z) := by
  have hb : ∀ᵐ z ∂volume.restrict D.W, b (D.point z).val = g (D.point z) := by
    have h' := ae_restrict_of_ae (s := D.V) hg.2
    rw [D.volume_eq] at h'
    obtain ⟨c,hc,hc'⟩ := D.domination
    apply (Measure.absolutelyContinuous_of_le_smul hc').ae_le
    filter_upwards [ae_of_ae_map D.point_meas.aemeasurable h'] with z hz
    exact hz (D.point z).property
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' D.openW.measurableSet).mp hb,
    (ae_restrict_iff' D.openW.measurableSet).mp (D.read_ae b)] with z hz he
  by_cases h : z ∈ D.W
  · rw [he h,hz h,rhs,Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  · rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from mt (@hs z) h)]
    simp

/-- The dual equation of ANNS I.8.40 follows from Green's formula and
the weak equation on the Dirichlet graph. -/
theorem duality (F : MetricFrame m Z) {u : Lp ℝ 2 μ × Lp Z 2 μ}
    {b : Lp ℝ 2 μ} {g : Ω → ℝ} (hg : SmoothRepresentative μ Ω h b g)
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) b u) :
    SolvesByDuality D.W D.op (fun _ => testPair (D.read u.1)) (fun _ => D.rhs g) := by
  intro K hK hk ψ hψ hs
  simp only [Fintype.sum_unique]
  change testPair (D.read u.1) (runSystem D.op ψ 0) = testPair (D.rhs g) (ψ 0)
  obtain ⟨v,w,hv,hw,he⟩ := D.on_tests ψ (hψ 0) (hk.of_isClosed_subset
    (isClosed_tsupport _) (hs 0)) ((hs 0).trans hK)
  have lv : ∀ y ∉ D.V, laplacian m v y = 0 ∧ laplacian m w y = 0 := by
    intro y hy
    have aux (a : smoothTests (H n) X) (ha : a ∈ testsIn (H n) D.V) : laplacian m a y = 0 := by
      have ht : y ∉ tsupport (a.val : X → ℝ) := fun h => hy (ha h)
      exact lap_constant m (notMem_tsupport_iff_eventuallyEq.mp ht)
    exact ⟨aux v hv,aux w hw⟩
  have sv : ∀ y ∉ D.V, v.val y = 0 ∧ w.val y = 0 := fun _ hy =>
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hy (hv h)),
      image_eq_zero_of_notMem_tsupport (fun h => hy (hw h))⟩
  have ht : tsupport (runSystem D.op ψ 0) ⊆ D.W := (run_support _ hk.isClosed hs 0).trans hK
  rw [D.read_pair u.1 _ _ (laplaceTest_ae v) (laplaceTest_ae w) lv _
      (fun z hz => image_eq_zero_of_notMem_tsupport (mt (@ht z) hz)) (fun z hz => (he z hz).2),
    F.weak_laplace hu v (fun _ h => D.inside (hv h)),
    F.weak_laplace hu w (fun _ h => D.inside (hw h)),D.rhs_pair hg _ ((hs 0).trans hK)]
  symm
  apply D.read_pair b _ _ (test_memLp μ v).coeFn_toLp (test_memLp μ w).coeFn_toLp sv
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (ψ 0) from
      fun h => hz (hK (hs 0 h))),mul_zero]
  · intro z hz
    rw [(he z hz).1]

include D in
/-- ANNS supplies the smooth L² representative. Descend it on the
part of the coordinate window where it agrees with the actual solution. -/
theorem local_regular (F : MetricFrame m Z) {u : Lp ℝ 2 μ × Lp Z 2 μ}
    {b : Lp ℝ 2 μ} {g : Ω → ℝ} (hg : SmoothRepresentative μ Ω h b g)
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) b u) :
    letI := h.charted
    ∃ (U : Set Ω) (f : Ω → ℝ), IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f U ∧
      ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, (⟨y,hy⟩ : Ω) ∈ U → u.1 y = f ⟨y,hy⟩ := by
  let := h.charted
  obtain ⟨W,hw,hx,v,hv,he⟩ := smooth_L2_of_duality D.openW D.center (by decide : 0 < 2)
    D.elliptic D.regular (u := fun _ => D.read u.1) (fun _ => D.rhs_smooth hg) (D.duality F hg hu)
  let f := fun z => (v 0 z).re
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp (hv 0)
  let V : Set Ω := Subtype.val ⁻¹' D.V
  let U := V ∩ (fun y : Ω => D.coord y.val) ⁻¹' W
  have hopen : IsOpen U := D.coord_smooth.continuousOn.isOpen_inter_preimage
    (D.openV.preimage continuous_subtypeVal) hw
  have ht : ∀ᵐ y ∂μ.restrict D.V, D.coord y ∈ W → u.1 y = f (D.coord y) := by
    rw [D.volume_eq]
    apply (ae_map_iff D.point_meas.aemeasurable
      ((D.coord_meas hw.measurableSet).imp (measurableSet_eq_fun
        (Lp.stronglyMeasurable u.1).measurable (hf.continuous.measurable.comp D.coord_meas)))).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_of_ae (s := D.W) (he 0),D.read_ae u.1,
      ae_restrict_mem D.openW.measurableSet] with z hz heq hz'
    rw [Function.comp_apply,D.right z hz']
    intro hW
    exact congrArg Complex.re (heq.symm.trans (hz hW))
  refine ⟨U,fun y => f (D.coord y.val),hopen,⟨D.mem,hx⟩,
    hf.contMDiff.comp_contMDiffOn (D.coord_smooth.mono inter_subset_left),?_⟩
  filter_upwards [(ae_restrict_iff' D.openV.measurableSet).mp ht] with y hy
  exact fun _ hz => hy hz.1 hz.2

end EllipticChart

theorem LocalEllipticCharts.regularity (F : MetricFrame m Z)
    (hc : LocalEllipticCharts μ Ω h m) :
    LocalInteriorRegularity μ Ω h (dirichletGraph μ F.grad Ω) := by
  let := h.charted
  rintro b ⟨g,hg⟩ u hu x
  exact (hc x).some.local_regular F hg hu

end DivisorNeighborhoods.Trace
