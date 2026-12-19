module

public import Bridges.TraceTestFormsV7

/-!
# The local test functional in the Dirichlet space of Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

open Coefficients Forms
variable {n : ℕ}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {Ω : TopologicalSpace.Opens X}

section Extension

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem on_open (z : Lp E 2 μ) :
    MemLp (fun y : Ω => z y.val) 2 (μ.comap (Subtype.val : Ω → X)) := by
  have h := (Lp.memLp z).restrict (Ω : Set X)
  rw [← map_comap_subtypeVal Ω.isOpen.measurableSet] at h
  exact (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).memLp_map_measure_iff.mp h

/-- Represent a test on Ω in the ambient space without changing any
of its pairings. The last integral identity also applies to forms
which are only locally integrable. -/
theorem put_test {v : Ω → E} (hv : MemLp v 2 (μ.comap (Subtype.val : Ω → X))) :
    ∃ r : Lp E 2 μ, ∀ q : X → E,
      (∫ x, ⟪q x,r x⟫_ℝ ∂μ) =
      ∫ y : Ω, ⟪q y.val,v y⟫_ℝ ∂μ.comap (Subtype.val : Ω → X) := by
  let w := Function.extend (Subtype.val : Ω → X) v (fun _ => 0)
  have he (x : Ω) : w x.val = v x := Subtype.val_injective.extend_apply _ _ _
  have hs : (Ω : Set X).indicator w = w := by
    funext x
    by_cases hx : x ∈ (Ω : Set X)
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    unfold w
    rw [Function.extend_apply' _ _ _ (by simpa using hx)]
  have hw : MemLp w 2 μ := by
    rw [← hs,memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
      ← map_comap_subtypeVal Ω.isOpen.measurableSet,
      (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).memLp_map_measure_iff]
    change MemLp (w ∘ (Subtype.val : Ω → X)) 2 (μ.comap (Subtype.val : Ω → X))
    rwa [show w ∘ (Subtype.val : Ω → X) = v from funext he]
  refine ⟨hw.toLp _,fun q => ?_⟩
  rw [← extendScalar_integral μ Ω (fun y => ⟪q y.val,v y⟫_ℝ)]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx,← hs]
  by_cases h : x ∈ Ω
  · rw [extendScalar,dite_eq_left h,indicator_of_mem (show x ∈ (Ω : Set X) from h),he ⟨x,h⟩]
  · simp [extendScalar,h]

end Extension

variable [T2Space X] [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]
    {κ : Kahler.Form (H n) Ω} {R : Reader κ}
    [IsFiniteMeasure (μ.comap (Subtype.val : Ω → X))]
    {p : Ω → Fiber n} (hp : TestDirection R (μ.comap (Subtype.val : Ω → X)) p)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scalar representative and the tensor need to agree with a
smooth potential only on the compact support of this particular test. -/
def Agrees (R : Reader κ) (K : Set Ω) (q : X → Fiber n) (b : Lp ℝ 2 μ)
    (f : Ω → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) : Prop :=
  ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X), y ∈ K →
    q y.val = R.value (hess f hf) y ∧ b y.val = f y

omit [T2Space X] in
include hp in
theorem TestDirection.functional (I : V →L[ℝ] Lp ℝ 2 μ)
    (g : Ω → ℝ) (hg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g) (hk : HasCompactSupport g) :
    ∃ (r : Space μ n) (l : V →L[ℝ] ℝ),
      (∀ q : X → Fiber n, (∫ x, ⟪q x,r x⟫_ℝ ∂μ) =
        ∫ y : Ω, g y * ⟪q y.val,p y⟫_ℝ ∂μ.comap (Subtype.val : Ω → X)) ∧
      ∀ (q : X → Fiber n) (u : V) (f : Ω → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f),
        Agrees R (tsupport g) q (I u) f hf → (∫ x, ⟪q x,r x⟫_ℝ ∂μ) = l u := by
  let ν := μ.comap (Subtype.val : Ω → X)
  obtain ⟨d,hd,hb⟩ := hp.bound
  have hm : MemLp (fun y => g y • p y) 2 ν := by
    have h : MemLp (fun y => ‖g y‖ * d y) 2 ν :=
      (hg.continuous.norm.mul hd).memLp_of_hasCompactSupport (hk.norm.mul_right (f' := d))
    apply h.mono' (hg.continuous.measurable.smul hp.meas).aestronglyMeasurable
    filter_upwards with y
    change ‖g y • p y‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  obtain ⟨r,hr⟩ := put_test hm
  obtain ⟨b,hb,hs,he⟩ := hp.transfer g hg hk
  have hb' : MemLp b 2 ν :=
    hb.memLp_of_hasCompactSupport (hk.of_isClosed_subset (isClosed_tsupport _) hs)
  obtain ⟨B,hB⟩ := put_test hb'
  have hp' (q : X → Fiber n) :
      (∫ x, ⟪q x,r x⟫_ℝ ∂μ) = ∫ y : Ω, g y * ⟪q y.val,p y⟫_ℝ ∂ν := by
    rw [hr]
    simp only [real_inner_smul_right,ν]
  refine ⟨r,(innerSL ℝ B).comp I,hp',?_⟩
  intro q u f hf ha
  change _ = ⟪B,I u⟫_ℝ
  rw [hp',real_inner_comm,L2.inner_def,hB]
  refine Eq.trans ?_ ((he f hf).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ha] with y hy
    by_cases h : y ∈ tsupport g
    · rw [(hy h).1]
    · simp [image_eq_zero_of_notMem_tsupport h]
  · apply integral_congr_ae
    filter_upwards [ha] with y hy
    rw [Real.inner_apply]
    by_cases h : y ∈ tsupport g
    · rw [(hy h).2]
    · simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport b from fun h' => h (hs h'))]

variable [SigmaCompactSpace Ω]

omit [IsFiniteMeasure (μ.comap (Subtype.val : Ω → X))] in
include hp in
private theorem TestDirection.integrable (z : Ω → Fiber n)
    (hz : LocallyIntegrable z (μ.comap (Subtype.val : Ω → X))) :
    LocallyIntegrable (fun y => ⟪z y,p y⟫_ℝ) (μ.comap (Subtype.val : Ω → X)) := by
  let : LocallyCompactSpace Ω := ChartedSpace.locallyCompactSpace (H n) Ω
  let : SecondCountableTopology Ω := ChartedSpace.secondCountable_of_sigmaCompact (H n) Ω
  obtain ⟨d,hd,hb⟩ := hp.bound
  have hnorm : LocallyIntegrable (fun y => ‖z y‖) (μ.comap (Subtype.val : Ω → X)) :=
    locallyIntegrable_iff.mpr fun K hK => (hz.integrableOn_isCompact hK).norm
  apply (hnorm.mul_continuous hd).mono (hz.aestronglyMeasurable.inner hp.meas.aestronglyMeasurable)
  filter_upwards with y
  apply (norm_inner_le_norm _ _).trans
  rw [norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_left ((hb y).trans (Real.le_norm_self _)) (norm_nonneg _)

include hp in
/-- Detect the pairing in a test direction on an open set by scalar
tests. A measurable choice of charts is sufficient. -/
theorem TestDirection.detect (hn : 2 ≤ n) (a : forms n Ω) (z : Space μ n)
    {D : Set Ω} (ho : IsOpen D)
    (he : ∀ g : Ω → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g → HasCompactSupport g →
      tsupport g ⊆ D →
      (∫ y : Ω, g y * ⟪z y.val,p y⟫_ℝ ∂μ.comap (Subtype.val : Ω → X)) =
       ∫ y : Ω, g y * ⟪R.extend a y.val,p y⟫_ℝ ∂μ.comap (Subtype.val : Ω → X)) :
    ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X), y ∈ D →
      ⟪z y.val - R.extend a y.val,p y⟫_ℝ = 0 := by
  let := Gluing.real_manifold (H n) Ω
  let : LocallyCompactSpace Ω := ChartedSpace.locallyCompactSpace (H n) Ω
  let ν := μ.comap (Subtype.val : Ω → X)
  have ha : LocallyIntegrable (fun y : Ω => R.extend a y.val) ν := by
    have h : LocallyIntegrable (R.value a) ν := by
      apply (R.norm_continuous hn a).locallyIntegrable.mono (R.measurable a).aestronglyMeasurable
      exact Eventually.of_forall fun y => by simp [Reader.value]
    exact h.congr (Eventually.of_forall fun y => by
      change R.value a y = R.extend a y.val
      rw [Reader.extend,dite_eq_left y.property])
  have hz := (on_open (Ω := Ω) z).locallyIntegrable (by norm_num)
  have h₁ := hp.integrable _ hz
  have h₂ := hp.integrable _ ha
  simp only [inner_sub_left]
  apply ho.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,H n)
    ((h₁.sub h₂).locallyIntegrableOn D)
  intro g hg hk hs
  simp only [Pi.sub_apply,smul_sub]
  rw [integral_sub (h₁.integrable_smul_left_of_hasCompactSupport hg.continuous hk)
    (h₂.integrable_smul_left_of_hasCompactSupport hg.continuous hk),sub_eq_zero]
  exact he g hg hk hs

end DivisorNeighborhoods.Trace.Tensor
