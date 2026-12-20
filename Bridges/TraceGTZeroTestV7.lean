module

public import Bridges.TraceGTWeakV7

/-!
# Testing at the flat face in Lemma 2.3

Multiply a smooth test by a transition from zero to one in a strip
of thickness 1/n. Tangential derivatives of the transition vanish.
In the normal direction the test is zero on the face, so its linear
decay compensates for the factor n in the derivative of the transition.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i j : Fin (r+1)} {φ : Box r → ℝ}
local notation "basis" => Pi.basisFun ℝ (Fin (r+1))
local notation "σ" => Real.smoothTransition

private def cutFace (i : Fin (r+1)) (n : ℕ) (z : Box r) :=
  σ ((n:ℝ) * z i - 1)

private theorem cut_smooth (i : Fin (r+1)) (n : ℕ) : ContDiff ℝ ∞ (cutFace i n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) i)).sub contDiff_const)

private theorem near_zero {n : ℕ} {z : Box r} (hz : (n:ℝ) * z i < 1) :
    φ * cutFace i n =ᶠ[𝓝 z] 0 := by
  have h : Continuous (fun x : Box r => (n:ℝ) * x i) := continuous_const.mul (continuous_apply i)
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hz)] with x hx
  have h' : (n:ℝ) * x i - 1 ≤ 0 := sub_nonpos.mpr (le_of_lt hx)
  simp [cutFace,Real.smoothTransition.zero_of_nonpos h']

private theorem near_one {n : ℕ} {z : Box r} (hz : 2 < (n:ℝ) * z i) :
    φ * cutFace i n =ᶠ[𝓝 z] φ := by
  have h : Continuous (fun x : Box r => (n:ℝ) * x i) := continuous_const.mul (continuous_apply i)
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hz)] with x hx
  change 2 < (n:ℝ) * x i at hx
  have h' : 1 ≤ (n:ℝ) * x i - 1 := by linarith
  simp [cutFace,Real.smoothTransition.one_of_one_le h']

private theorem cut_support (i : Fin (r+1)) (n : ℕ) :
    tsupport (φ * cutFace i n) ⊆ {z | 0 < z i} := by
  intro z hz
  by_contra h
  have hi : z i ≤ 0 := not_lt.mp h
  exact (notMem_tsupport_iff_eventuallyEq.mpr (near_zero (φ := φ)
    ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hi).trans_lt zero_lt_one))) hz

private theorem face_decay (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hz : ∀ z : Box r, z i = 0 → φ z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Box r, ‖φ z‖ ≤ C * ‖z i‖ := by
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro z
  let y := z - Pi.single i (z i)
  have hy : y i = 0 := by simp [y]
  have he : z - y = Pi.single i (z i) := sub_sub_cancel _ _
  have hs := (convex_univ (𝕜 := ℝ) (E := Box r)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hC x)
    (mem_univ y) (mem_univ z)
  rwa [hz y hy,sub_zero,he,Pi.norm_single] at hs

private theorem cut_partial (hφ : ContDiff ℝ ∞ φ) (i j : Fin (r+1)) (n : ℕ) (z : Box r) :
    partialR j (φ * cutFace i n) z =
      φ z * (deriv σ ((n:ℝ) * z i - 1) * ((n:ℝ) * (basis j) i)) +
      cutFace i n z * partialR j φ z := by
  have hs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have he := ((hasFDerivAt_apply (𝕜 := ℝ) i z).const_mul (n:ℝ)).sub_const 1
  have hd := ((hs.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z he
  have hp := (hφ.differentiable (by simp) z).hasFDerivAt.mul hd
  change partialR j (φ * (σ ∘ fun x => (n:ℝ) * x i - 1)) z = _
  rw [partialR,hp.fderiv]
  rfl

private theorem cut_bound (i : Fin (r+1)) (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ z : Box r, ‖(φ * cutFace i n) z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  refine ⟨C,fun n z => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by
    rw [Real.norm_eq_abs,cutFace,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _)).trans (hC _)

private theorem transition_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hz : j = i → ∀ z : Box r, z i = 0 → φ z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ z : Box r, 1 ≤ (n:ℝ) * z i → (n:ℝ) * z i ≤ 2 →
      ‖φ z * (deriv σ ((n:ℝ) * z i - 1) * ((n:ℝ) * (basis j) i))‖ ≤ C := by
  by_cases he : j = i
  · subst j
    obtain ⟨C,hC,h⟩ := face_decay hφ hc (hz rfl)
    have hs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hs.continuous_deriv (by simp)).continuousOn
    have hD₀ := (norm_nonneg _).trans (hD 0 (by simp))
    refine ⟨C * D * 2,by positivity,?_⟩
    intro n z h₁ h₂
    have h₃ : (n:ℝ) * z i - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    rw [Pi.basisFun_apply,Pi.single_eq_same,mul_one,norm_mul,norm_mul]
    calc
      _ ≤ (C * ‖z i‖) * (D * ‖(n:ℝ)‖) := mul_le_mul (h z)
        (mul_le_mul_of_nonneg_right (hD _ h₃) (norm_nonneg _))
        (by positivity) (by positivity)
      _ = C * D * ‖(n:ℝ) * z i‖ := by rw [norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h₁)]
        exact h₂) (by positivity)
  · refine ⟨0,le_rfl,fun n z _ _ => ?_⟩
    simp [Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm he)]

private theorem cut_partial_bound (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hz : j = i → ∀ z : Box r, z i = 0 → φ z = 0) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ z : Box r, ‖partialR j (φ * cutFace i n) z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := transition_bound hφ hc hz
  have hd : Continuous (partialR j φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨D,hD⟩ := (hc.fderiv_apply ℝ (basis j)).exists_bound_of_continuous hd
  refine ⟨C + D,fun n z => ?_⟩
  rcases lt_or_ge ((n:ℝ) * z i) 1 with h₁ | h₁
  · rw [partialR,(near_zero (φ := φ) h₁).fderiv_eq]
    have hD₀ := (norm_nonneg _).trans (hD z)
    simpa using add_nonneg hC hD₀
  rcases lt_or_ge 2 ((n:ℝ) * z i) with h₂ | h₂
  · rw [partialR,(near_one (φ := φ) h₂).fderiv_eq]
    exact (hD z).trans (le_add_of_nonneg_left hC)
  rw [cut_partial hφ]
  refine (norm_add_le _ _).trans (add_le_add (h n z h₁ h₂) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Real.norm_eq_abs,cutFace,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _)).trans (hD z)

private theorem cut_limit {f : Box r → ℝ} (hf : MemLp f 2 volume)
    {K : Set (Box r)} (hK : IsCompact K) {w : ℕ → Box r → ℝ} {w₀ : Box r → ℝ}
    (hw : ∀ n, Continuous (w n)) (hs : ∀ n, tsupport (w n) ⊆ K)
    (hb : ∃ C : ℝ, ∀ n z, ‖w n z‖ ≤ C)
    (ht : ∀ z : Box r, 0 < z i → ∀ᶠ n in atTop, w n z = w₀ z)
    (hz : ∀ z : Box r, z i ≤ 0 → ∀ n, w n z = 0) :
    Tendsto (fun n => ∫ z, f z * w n z) atTop
      (𝓝 (∫ z in {z : Box r | 0 < z i}, f z * w₀ z)) := by
  obtain ⟨C,hC⟩ := hb
  have hm : MeasurableSet {z : Box r | 0 < z i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  rw [← integral_indicator hm]
  have hmem : MemLp (K.indicator (fun _ => C)) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet C
      (Or.inr hK.measure_lt_top.ne)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => hf.aestronglyMeasurable.mul (hw n).aestronglyMeasurable)
    (hf.norm.integrable_mul hmem) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      exact hC _ _
    · rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport (fun h' => h (hs n h')),
        norm_zero]
  · apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    by_cases h : 0 < z i
    · rw [indicator_of_mem (show z ∈ {z : Box r | 0 < z i} from h)]
      exact (ht z h).mono fun _ hn => congrArg (f z * ·) hn.symm
    · rw [indicator_of_notMem (show z ∉ {z : Box r | 0 < z i} from h)]
      exact Eventually.of_forall fun n => by simp only [hz z (not_lt.mp h) n,mul_zero]

/-- A weak partial derivative on the open positive half-space can be
tested against smooth compactly supported functions reaching the face.
Only the normal derivative requires vanishing of the test on the face. -/
theorem face_test {f d : Box r → ℝ} {i j : Fin (r+1)} (hf : MemLp f 2 volume)
    (hd : MemLp d 2 volume)
    (he : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ {z | 0 < z i} →
      HasCompactSupport ψ → (∫ z, f z * partialR j ψ z) = -(∫ z, d z * ψ z))
    {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hz : j = i → ∀ z : Box r, z i = 0 → φ z = 0) :
    (∫ z in {z : Box r | 0 < z i}, f z * partialR j φ z) =
      -(∫ z in {z : Box r | 0 < z i}, d z * φ z) := by
  let w := fun n => φ * cutFace i n
  have hw (n) : ContDiff ℝ ∞ (w n) := hφ.mul (cut_smooth i n)
  have hs (n) : tsupport (w n) ⊆ tsupport φ := tsupport_mul_subset_left
  have hu (z : Box r) (h : 0 < z i) : ∀ᶠ n in atTop, w n =ᶠ[𝓝 z] φ := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const h
    exact (ht.eventually (eventually_gt_atTop 2)).mono fun n hn => near_one hn
  have hl (z : Box r) (h : z i ≤ 0) (n : ℕ) : w n =ᶠ[𝓝 z] 0 :=
    near_zero ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h).trans_lt zero_lt_one)
  have h₁ := cut_limit (i := i) (w := fun n => partialR j (w n)) (w₀ := partialR j φ)
    hf hc.isCompact (fun n => ((hw n).continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun n => (tsupport_fderiv_apply_subset ℝ _).trans (hs n)) (cut_partial_bound hφ hc hz)
    (fun z h => (hu z h).mono fun n hn => by rw [partialR,hn.fderiv_eq]; rfl)
    (fun z h n => by rw [partialR,(hl z h n).fderiv_eq]; simp)
  have h₂ := cut_limit (i := i) (w := w) (w₀ := φ) hd hc.isCompact
    (fun n => (hw n).continuous) hs (cut_bound i hc hφ)
    (fun z h => (hu z h).mono fun _ hn => hn.self_of_nhds)
    (fun z h n => (hl z h n).self_of_nhds)
  exact tendsto_nhds_unique h₁ (h₂.neg.congr' (Eventually.of_forall fun n =>
    (he (w n) (hw n) (cut_support i n) hc.mul_right).symm))

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
