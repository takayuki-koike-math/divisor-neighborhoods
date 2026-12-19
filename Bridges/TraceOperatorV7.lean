module

public import Bridges.TraceEllipticV7

/-!
# The real coordinate operator of Lemma 2.1

Start from the coordinate divergence formula for the metric Laplacian.
Use the ANNS differential expressions to obtain the second-order coefficient
array and its principal symbol. The chart tests are extended by zero.
The chart is shrunk using positivity of the density at its center.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter MeasureTheory ANNS.ChapterIII ComplexTangent
open ComplexGeometry (Atlas)
open ANNS.EllipticLocal ANNS.CoordinatePDE MetricFrame
open scoped Matrix Topology InnerProductSpace Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

namespace Divergence

variable {d : ℕ} (a : Fin d → Fin d → Chart d → ℝ) {W : Set (Chart d)}

def partialR (i : Fin d) (f : Chart d → ℝ) (z : Chart d) :=
  fderiv ℝ f z (Pi.basisFun ℝ (Fin d) i)

def realOp (f : Chart d → ℝ) (z : Chart d) : ℝ :=
  ∑ i, partialR i (fun y => ∑ j, a i j y * partialR j f y) z

def op (f : Chart d → ℂ) (z : Chart d) : ℂ :=
  ∑ i, diff [i] (fun y => ∑ j, (a i j y : ℂ) * diff [j] f y) z

def principal (z ξ : Chart d) : ℂ :=
  ∑ i, (ξ i : ℂ) * ∑ j, (a i j z : ℂ) * (ξ j : ℂ)

theorem expression (ho : IsOpen W) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) W) :
    Expression W 2 (op a) (principal a) := by
  have ht (i j : Fin d) : Expression W 1
      (fun f y => (a i j y : ℂ) * diff [j] f y)
      (fun y ξ => (a i j y : ℂ) * (ξ j : ℂ)) := by
    apply (Expression.atom ho [j] le_rfl
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (ha i j))).congr
    · intro f _ y _
      rfl
    · intro y _ ξ
      simp [topWord,realCovector]
  exact Expression.sum Finset.univ fun i => (Expression.sum Finset.univ (ht i)).derivative ho i

theorem coefficients (ho : IsOpen W) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) W) :
    ∃ B : Coefficients d 1 2, SmoothCoefficients W B ∧
      (∀ ψ : Fin 1 → Chart d → ℂ, ContDiff ℝ ∞ (ψ 0) →
        EqOn (runSystem B ψ 0) (op a (ψ 0)) W) ∧
      ∀ z ∈ W, ∀ ξ, symbolMatrix B z (realCovector ξ) 0 0 = principal a z ξ := by
  obtain ⟨B,hB,hr,hs⟩ := realize_entries (r := 1) (fun _ _ => op a)
    (fun z ξ => Matrix.of fun _ _ => principal a z ξ) (fun _ _ => expression a ho ha)
  refine ⟨B,hB,?_,fun z hz ξ => by rw [hs z hz ξ]; rfl⟩
  intro ψ hψ
  have hψ' (i : Fin 1) : ContDiff ℝ ∞ (ψ i) := by fin_cases i; exact hψ
  intro y hy
  simpa only [Fintype.sum_unique,show (default : Fin 1) = 0 from Subsingleton.elim _ _] using
    hr ψ hψ' 0 hy

theorem elliptic {B : Coefficients d 1 2} {z : Chart d}
    (hs : ∀ ξ, symbolMatrix B z (realCovector ξ) 0 0 = principal a z ξ)
    (hp : (Matrix.of fun i j => a i j z).PosDef) : EllipticAt B z := by
  intro ξ hξ
  have h : principal a z ξ ≠ 0 := by
    have hq := hp.dotProduct_mulVec_pos hξ
    have he : principal a z ξ = ((star ξ ⬝ᵥ ((Matrix.of fun i j => a i j z) *ᵥ ξ) : ℝ) : ℂ) := by
      simp [principal,Matrix.mulVec,dotProduct,Complex.ofReal_sum]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hq.ne'
  intro u v huv
  funext i
  fin_cases i
  have he := congrFun huv 0
  simp only [symbol,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fintype.sum_unique] at he
  exact mul_left_cancel₀ ((hs ξ).symm ▸ h) he

theorem component (ho : IsOpen W) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) W)
    (L : ℂ →L[ℝ] ℝ) {f : Chart d → ℂ} (hf : ContDiff ℝ ∞ f) {z : Chart d} (hz : z ∈ W) :
    L (op a f z) = realOp a (L ∘ f) z := by
  have hd {g : Chart d → ℂ} {y : Chart d} (hg : DifferentiableAt ℝ g y) (i : Fin d) :
      L (diff [i] g y) = partialR i (L ∘ g) y := by
    rw [partialR,fderiv_comp _ L.differentiableAt hg,ContinuousLinearMap.fderiv]
    rfl
  rw [op,map_sum,realOp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let G := fun y => ∑ j, (a i j y : ℂ) * diff [j] f y
  have hg : ContDiffOn ℝ ∞ G W := ContDiffOn.sum fun j _ =>
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (ha i j)).mul (diff_smooth ho hf.contDiffOn [j])
  rw [hd ((hg.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) i]
  have he : L ∘ G = (fun y => ∑ j, a i j y * partialR j (L ∘ f) y) := by
    funext y
    simp only [Function.comp_apply,G,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.real_smul,map_smul,hd (hf.differentiable (by simp) y)]
    rfl
  rw [he]

theorem realOp_congr {f g : Chart d → ℝ} (ho : IsOpen W) (he : EqOn f g W) :
    EqOn (realOp a f) (realOp a g) W := by
  intro z hz
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : (fun y => ∑ j, a i j y * partialR j f y) =ᶠ[𝓝 z]
      (fun y => ∑ j, a i j y * partialR j g y) := by
    filter_upwards [ho.mem_nhds hz] with y hy
    simp only [partialR,(he.eventuallyEq_of_mem (ho.mem_nhds hy)).fderiv_eq]
  exact congrArg (fun t : Chart d →L[ℝ] ℝ => t (Pi.basisFun ℝ (Fin d) i)) hh.fderiv_eq

end Divergence

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X)
    (Ω : TopologicalSpace.Opens X) {A : Atlas Ω} (h : A.Pure n)
    [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))

/-- The local formula for the real Laplace–Beltrami operator. The coefficient
matrix consists of the contravariant metric entries times the volume
density. Only the value at the center is used for positive definiteness. -/
structure OperatorChart (x : Ω) where
  e : OpenPartialHomeomorph X (Chart (2*n))
  mem : x.val ∈ e.source
  inside : e.source ⊆ Ω
  back_meas : Measurable e.symm
  ambient : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,Chart (2*n)) ∞ e e.source
  coord_smooth : letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,Chart (2*n)) ∞
      (fun y : Ω => e y.val) (Subtype.val ⁻¹' e.source)
  point_smooth : letI := h.charted
    ContMDiffOn 𝓘(ℝ,Chart (2*n)) 𝓘(ℝ,H n) ∞
      (fun z => if hz : z ∈ e.target then (⟨e.symm z,inside (e.map_target hz)⟩ : Ω) else x)
      e.target
  ρ : Chart (2*n) → ℝ≥0
  smooth : ContDiffOn ℝ ∞ (fun z => (ρ z : ℝ)) e.target
  density_pos : 0 < ρ (e x.val)
  volume_eq : μ.restrict e.source = Measure.map e.symm
    ((volume.restrict e.target).withDensity (fun z => (ρ z : ℝ≥0∞)))
  a : Fin (2*n) → Fin (2*n) → Chart (2*n) → ℝ
  regular : ∀ i j, ContDiffOn ℝ ∞ (a i j) e.target
  positive : (Matrix.of fun i j => a i j (e x.val)).PosDef
  divergence : ∀ v : smoothTests (H n) X, ∀ z ∈ e.target,
    Divergence.realOp a (v.val ∘ e.symm) z = (ρ z : ℝ) * laplacian m v (e.symm z)

def LocalOperatorCharts : Prop := ∀ x : Ω, Nonempty (OperatorChart μ Ω h m x)

namespace OperatorChart
variable {μ Ω h m} {x : Ω} (D : OperatorChart μ Ω h m x)

omit [OpensMeasurableSpace X] in
/-- A test supported inside the chart is already zero near its boundary. -/
theorem extend_test {f : Chart (2*n) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) {S : Set (Chart (2*n))} (hS : S ⊆ D.e.target) (hs : tsupport f ⊆ S)
    (L : ℂ →L[ℝ] ℝ) :
    ∃ v : smoothTests (H n) X, v ∈ testsIn (H n) (D.e.source ∩ D.e ⁻¹' S) ∧
      EqOn (v.val ∘ D.e.symm) (L ∘ f) D.e.target := by
  let K := D.e.symm '' tsupport f
  have hK : IsCompact K := hk.image_of_continuousOn (D.e.continuousOn_symm.mono (hs.trans hS))
  have hV : K ⊆ D.e.source := image_subset_iff.mpr fun z hz => D.e.map_target (hS (hs hz))
  have hS' : K ⊆ D.e ⁻¹' S := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_preimage,D.e.right_inv (hS (hs hz))]
    exact hs hz
  let F := D.e.source.indicator (fun y => L (f (D.e y)))
  have ht : tsupport F ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_cases h : y ∈ D.e.source
    · refine ⟨D.e y,subset_tsupport f ?_,D.e.left_inv h⟩
      intro he
      apply hy
      change D.e.source.indicator (fun z => L (f (D.e z))) y = 0
      rw [indicator_of_mem h,he,map_zero]
    · exact False.elim (hy (indicator_of_notMem h _))
  have hF : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ F := by
    intro y
    by_cases h : y ∈ D.e.source
    · have hd := (L.contDiff.comp hf).contMDiff.comp_contMDiffOn D.ambient
      apply (hd.contMDiffAt (D.e.open_source.mem_nhds h)).congr_of_eventuallyEq
      filter_upwards [D.e.open_source.mem_nhds h] with z hz
      exact indicator_of_mem hz _
    · have hn : y ∉ tsupport F := mt (@ht y) (mt (@hV y) h)
      exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  refine ⟨⟨⟨F,hF⟩,hK.of_isClosed_subset (isClosed_tsupport _) ht⟩,ht.trans (subset_inter hV hS'),?_⟩
  intro z hz
  change D.e.source.indicator (fun y => L (f (D.e y))) (D.e.symm z) = L (f z)
  rw [indicator_of_mem (D.e.map_target hz),D.e.right_inv hz]

omit [OpensMeasurableSpace X] in
theorem tests {f : Chart (2*n) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) {S : Set (Chart (2*n))} (hS : S ⊆ D.e.target) (hs : tsupport f ⊆ S) :
    ∃ v w : smoothTests (H n) X, v ∈ testsIn (H n) (D.e.source ∩ D.e ⁻¹' S) ∧
      w ∈ testsIn (H n) (D.e.source ∩ D.e ⁻¹' S) ∧
      ∀ z ∈ D.e.target,
        f z = (v.val (D.e.symm z) : ℂ) + Complex.I * w.val (D.e.symm z) ∧
        Divergence.op D.a f z = (D.ρ z : ℝ) *
          ((laplacian m v (D.e.symm z) : ℂ) + Complex.I * laplacian m w (D.e.symm z)) := by
  obtain ⟨v,hv,hv'⟩ := D.extend_test hf hk hS hs Complex.reCLM
  obtain ⟨w,hw,hw'⟩ := D.extend_test hf hk hS hs Complex.imCLM
  refine ⟨v,w,hv,hw,fun z hz => ?_⟩
  have he (L : ℂ →L[ℝ] ℝ) (u : smoothTests (H n) X)
      (hu : EqOn (u.val ∘ D.e.symm) (L ∘ f) D.e.target) :
      L (Divergence.op D.a f z) = (D.ρ z : ℝ) * laplacian m u (D.e.symm z) := by
    rw [Divergence.component D.a D.e.open_target D.regular L hf hz,
      Divergence.realOp_congr D.a D.e.open_target hu.symm hz,D.divergence u z hz]
  constructor
  · rw [show v.val (D.e.symm z) = (f z).re from hv' hz,
      show w.val (D.e.symm z) = (f z).im from hw' hz,mul_comm Complex.I,
      Complex.re_add_im]
  · have hr : (Divergence.op D.a f z).re = _ := he Complex.reCLM v hv'
    have hi : (Divergence.op D.a f z).im = _ := he Complex.imCLM w hw'
    apply Complex.ext <;> simp [hr,hi]

def coord (y : X) := if y ∈ D.e.source then D.e y else 0

def point (z : Chart (2*n)) : Ω :=
  if hz : z ∈ D.e.target then ⟨D.e.symm z,D.inside (D.e.map_target hz)⟩ else x

def weight (z : Chart (2*n)) : ℝ≥0 := if z ∈ D.e.target then D.ρ z else 0

omit [OpensMeasurableSpace X] in
theorem point_val {z : Chart (2*n)} (hz : z ∈ D.e.target) : (D.point z).val = D.e.symm z := by
  rw [point,dite_eq_left hz]

theorem coord_meas : Measurable D.coord :=
  D.e.continuousOn.measurable_piecewise continuousOn_const D.e.open_source.measurableSet

omit [OpensMeasurableSpace X] in
theorem point_meas : Measurable (fun z => (D.point z).val) := by
  have he : (fun z => (D.point z).val) =
      (fun z => if z ∈ D.e.target then D.e.symm z else x.val) := by
    funext z
    by_cases h : z ∈ D.e.target <;> simp [point,h]
  rw [he]
  exact Measurable.ite D.e.open_target.measurableSet D.back_meas measurable_const

omit [OpensMeasurableSpace X] in
theorem weight_meas : Measurable D.weight := by
  have hc : ContinuousOn D.ρ D.e.target :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp D.smooth.continuousOn).subtype_mk
        (fun z => (D.ρ z).property))
  exact hc.measurable_piecewise continuousOn_const D.e.open_target.measurableSet

omit [OpensMeasurableSpace X] in
theorem integral_chart :
    μ.restrict D.e.source = Measure.map (fun z => (D.point z).val)
      ((volume.restrict D.e.target).withDensity (fun z => (D.weight z : ℝ≥0∞))) := by
  have he : (volume.restrict D.e.target).withDensity (fun z => (D.weight z : ℝ≥0∞)) =
      (volume.restrict D.e.target).withDensity (fun z => (D.ρ z : ℝ≥0∞)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem D.e.open_target.measurableSet] with z hz
    rw [weight,ite_eq_left hz]
  rw [he,D.volume_eq]
  apply Measure.map_congr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem D.e.open_target.measurableSet] with z hz
  exact (D.point_val hz).symm

theorem restrict_chart {S : Set (Chart (2*n))} (ho : IsOpen S) (hs : S ⊆ D.e.target) :
    μ.restrict (D.e.source ∩ D.e ⁻¹' S) = Measure.map (fun z => (D.point z).val)
      ((volume.restrict S).withDensity (fun z => (D.weight z : ℝ≥0∞))) := by
  let V := D.e.source ∩ D.e ⁻¹' S
  let p := fun z => (D.point z).val
  have hv : MeasurableSet V := (D.e.isOpen_inter_preimage ho).measurableSet
  have hm : MeasurableSet (p ⁻¹' V) := D.point_meas hv
  have he : (p ⁻¹' V) ∩ D.e.target = S := by
    ext z
    constructor
    · rintro ⟨hz,ht⟩
      have h' : D.e (D.point z).val ∈ S := hz.2
      rwa [D.point_val ht,D.e.right_inv ht] at h'
    · intro hz
      refine ⟨?_,hs hz⟩
      change (D.point z).val ∈ V
      rw [D.point_val (hs hz)]
      exact ⟨D.e.map_target (hs hz),by rw [mem_preimage,D.e.right_inv (hs hz)]; exact hz⟩
  rw [← Measure.restrict_restrict_of_subset (show V ⊆ D.e.source from inter_subset_left),
    D.integral_chart,Measure.restrict_map D.point_meas hv,restrict_withDensity hm,
    Measure.restrict_restrict hm,he]

omit [OpensMeasurableSpace X] in
/-- The density is bounded away from zero after shrinking the chart. -/
theorem small_target :
    ∃ S : Set (Chart (2*n)), IsOpen S ∧ S ⊆ D.e.target ∧ D.e x.val ∈ S ∧
      ∃ c : ℝ≥0, ∀ z ∈ S, 1 ≤ c * D.weight z := by
  obtain ⟨b,hb,hb'⟩ := exists_between D.density_pos
  let S := D.e.target ∩ (fun z => (D.ρ z : ℝ)) ⁻¹' Ioi (b : ℝ)
  have ho : IsOpen S := D.smooth.continuousOn.isOpen_inter_preimage D.e.open_target isOpen_Ioi
  refine ⟨S,ho,inter_subset_left,⟨D.e.map_source D.mem,NNReal.coe_lt_coe.mpr hb'⟩,b⁻¹,?_⟩
  intro z hz
  rw [weight,ite_eq_left hz.1]
  have h : b < D.ρ z := NNReal.coe_lt_coe.mp hz.2
  exact (inv_mul_cancel₀ hb.ne').symm.le.trans (mul_le_mul_of_nonneg_left h.le (by positivity))

include D in
theorem elliptic : Nonempty (EllipticChart μ Ω h m x) := by
  obtain ⟨S,ho,hS,hx,hl⟩ := D.small_target
  obtain ⟨B,hB,hr,hs⟩ := Divergence.coefficients D.a D.e.open_target D.regular
  refine ⟨{
    V := D.e.source ∩ D.e ⁻¹' S
    W := S
    openV := D.e.isOpen_inter_preimage ho
    openW := ho
    inside := inter_subset_left.trans D.inside
    mem := ⟨D.mem,hx⟩
    coord := D.coord
    point := D.point
    center := by rw [coord,ite_eq_left D.mem]; exact hx
    right := fun z hz => by
      rw [coord,D.point_val (hS hz),ite_eq_left (D.e.map_target (hS hz)),D.e.right_inv (hS hz)]
    coord_meas := D.coord_meas
    point_meas := D.point_meas
    coord_smooth := by
      let := h.charted
      apply (D.coord_smooth.mono (preimage_mono inter_subset_left)).congr
      intro y hy
      exact ite_eq_left hy.1
    point_smooth := by
      let := h.charted
      exact D.point_smooth.mono hS
    ρ := D.weight
    meas := D.weight_meas
    smooth := by
      apply (D.smooth.mono hS).congr
      intro z hz
      rw [weight,ite_eq_left (hS hz)]
    lower := hl
    volume_eq := D.restrict_chart ho hS
    op := B
    regular := fun i j k => (hB i j k).mono hS
    elliptic := by
      rw [coord,ite_eq_left D.mem]
      exact Divergence.elliptic D.a (hs _ (D.e.map_source D.mem)) D.positive
    on_tests := ?_ }⟩
  intro ψ hψ hk hsub
  obtain ⟨v,w,hv,hw,he⟩ := D.tests hψ hk hS hsub
  refine ⟨v,w,hv,hw,fun z hz => ?_⟩
  rw [D.point_val (hS hz),weight,ite_eq_left (hS hz),hr ψ hψ (hS hz)]
  exact he z (hS hz)

end OperatorChart

theorem LocalOperatorCharts.elliptic (hr : LocalOperatorCharts μ Ω h m) :
    LocalEllipticCharts μ Ω h m :=
  fun x => (hr x).some.elliptic

end DivisorNeighborhoods.Trace
