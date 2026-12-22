module

public import Bridges.TraceEnergyV7

/-!
# A prescribed nonnegative test function in Lemma 2.3

Divide the test by a positive bound and split each existing weight
into its product with this normalized test and with the complementary
factor. This keeps the same Stein opens and cutoffs.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Set Filter Kahler Exterior Coefficients
open MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {Ω : TopologicalSpace.Opens X} {φ : X → ℝ}

namespace SteinCover

private theorem test_scale (h : Continuous φ) (hk : HasCompactSupport φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * φ x ≤ 1 := by
  obtain ⟨M,hM⟩ := hk.bddAbove_image h.continuousOn
  have hb : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨_,inv_pos.mpr hb,fun x => ?_⟩
  rw [inv_mul_le_iff₀ hb,mul_one]
  by_cases hx : φ x = 0
  · exact hx.le.trans hb.le
  · exact (hM (mem_image_of_mem φ (subset_tsupport φ hx))).trans (le_max_right _ _)

variable (s : SteinCover n Ω)

private def part (f : X → ℝ) : Bool → X → ℝ
  | true => f
  | false => 1 - f

private def splitWeights (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ)
    (hb : ∀ x, φ x ∈ Icc 0 1) :
    LocalWeights n Ω (fun i : Bool × s.ι => (s.V i.2 : Set X)) where
  φ i := part φ i.1 * s.weights.φ i.2
  smooth := by
    rintro ⟨b,j⟩
    apply ContMDiff.mul _ (s.weights.smooth j)
    cases b
    · exact contMDiff_const.sub hf
    · exact hf
  compact i := (s.weights.compact i.2).mul_left
  supported i := tsupport_mul_subset_right.trans (s.weights.supported i.2)
  nonneg := by
    rintro ⟨b,j⟩ x
    refine mul_nonneg ?_ (s.weights.nonneg j x)
    cases b
    · exact sub_nonneg.mpr (hb x).2
    · exact (hb x).1
  le_one := by
    rintro ⟨b,j⟩ x
    refine (mul_le_of_le_one_left (s.weights.nonneg j x) ?_).trans (s.weights.le_one j x)
    cases b
    · exact sub_le_self 1 (hb x).1
    · exact (hb x).2
  one := by
    intro x hx
    filter_upwards [s.weights.one x hx] with y hy
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [part,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,← Finset.mul_sum,hy]
    ring

private def splitCover (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ)
    (hb : ∀ x, φ x ∈ Icc 0 1) : SteinCover n Ω where
  ι := Bool × s.ι
  first := (false,s.first)
  V i := s.V i.2
  covered := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (s.covered hx)
    exact mem_iUnion.mpr ⟨(true,j),hj⟩
  compact i := s.compact i.2
  chart i := s.chart i.2
  stein i := s.stein i.2
  localStein i := s.localStein i.2
  weights := s.splitWeights hf hb
  χ i := s.χ i.2
  smooth i := s.smooth i.2
  support i := s.support i.2
  one i x hx := s.one i.2 x (tsupport_mul_subset_right hx)
  bound i := s.bound i.2

theorem prescribe (s : SteinCover n Ω) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ)
    (hk : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) :
    ∃ (t : SteinCover n Ω) (J : Finset t.ι) (c : ℝ), 0 < c ∧
      ∀ x ∈ (Ω : Set X), ∀ᶠ y in 𝓝 x, ∑ j ∈ J, t.weights.φ j y = c * φ y := by
  obtain ⟨c,hc,hb⟩ := test_scale hf.continuous hk
  let f : X → ℝ := fun x => c * φ x
  have hs : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f := contMDiff_const.mul hf
  have h : ∀ x, f x ∈ Icc 0 1 := fun x => ⟨mul_nonneg hc.le (hn x),hb x⟩
  let e : s.ι ↪ Bool × s.ι := ⟨fun j => (true,j),fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨s.splitCover hs h,Finset.univ.map e,c,hc,?_⟩
  intro x hx
  filter_upwards [s.weights.one x (subset_closure hx)] with y hy
  rw [Finset.sum_map]
  change (∑ j, f y * s.weights.φ j y) = f y
  rw [← Finset.mul_sum,hy,mul_one]

/-- The corresponding partial sum in the error term of Lemma 2.3. -/
theorem levi_sum (t : SteinCover n Ω) {J : Finset t.ι} {c : ℝ}
    (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ)
    (hs : ∀ x ∈ (Ω : Set X), ∀ᶠ y in 𝓝 x, ∑ j ∈ J, t.weights.φ j y = c * φ y) (x : Ω) :
    ∑ j ∈ J, t.weights.errorForm j x = c • levi (H n) φ x.val := by
  let z := chartAt (H n) x.val x.val
  let f := fun j => localFn (H n) (t.weights.φ j) x.val
  let g := localFn (H n) φ x.val
  have hu (j) : ContDiffAt ℝ 2 (f j) z :=
    (Coordinates.smooth_pull (t.weights.smooth j x.val)).of_le (by simp)
  have hg : ContDiffAt ℝ 2 g z := (Coordinates.smooth_pull (hf x.val)).of_le (by simp)
  have he : (fun y => ∑ j ∈ J, f j y) =ᶠ[𝓝 z] (fun y => c • g y) :=
    Coordinates.pull_eventually (H n) x.val (hs x.val x.property)
  have hfu : ∀ᶠ y in 𝓝 z, ∀ j ∈ J, DifferentiableAt ℝ (f j) y := by
    exact (J.eventually_all (p := fun j y => DifferentiableAt ℝ (f j) y)).mpr
      (fun j _ => ((hu j).eventually (by norm_num)).mono fun y hy =>
        hy.differentiableAt (by simp))
  have de : (fun y => ∑ j ∈ J, fderiv ℝ (f j) y) =ᶠ[𝓝 z] fun y => c • fderiv ℝ g y := by
    filter_upwards [hfu, hg.eventually (by norm_num), eventually_eventually_nhds.mpr he]
      with y hfy hgy hey
    change (fun v => ∑ j ∈ J, f j v) =ᶠ[𝓝 y] (fun v => c • g v) at hey
    rw [← fderiv_fun_sum hfy, ← fderiv_fun_const_smul (hgy.differentiableAt (by simp)),
      hey.fderiv_eq]
  have h2 := de.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (fun i _ => ((hu i).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero),
    fderiv_fun_const_smul ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)] at h2
  change ∑ j ∈ J, Connection.ddc (f j) z = c • Connection.ddc g z
  apply ext₂
  intro v w
  rw [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,ddc_eval hg]
  simp only [fun j => ddc_eval (hu j) v w]
  rw [← Complex.ofReal_sum, ← Finset.sum_div,Finset.sum_sub_distrib]
  simp only [← sum_apply,h2,smul_apply,smul_eq_mul]
  rw [← mul_sub, mul_div_assoc,Complex.ofReal_mul,Complex.real_smul]

end SteinCover

namespace ErrorPairing
variable [MeasurableSpace X] {μ : Measure X}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {t : SteinCover n Ω} (A : ErrorPairing t μ Z)

open Classical in
/-- The error density for the given test, extended by zero off Ω. -/
def test (φ : X → ℝ) (z : Lp Z 2 μ) (x : X) : ℝ :=
  if hx : x ∈ Ω then ⟪A.coeff ⟨x,hx⟩ (levi (H n) φ x) (z x),z x⟫_ℝ else 0

/-- Summing the local errors for the selected weights gives the error
integral with the same factor as on the left of the inequality. -/
theorem «partial» {J : Finset t.ι} {c : ℝ} (hc : 0 < c)
    (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ)
    (hs : ∀ x ∈ (Ω : Set X), ∀ᶠ y in 𝓝 x, ∑ j ∈ J, t.weights.φ j y = c * φ y)
    (z : Lp Z 2 μ) :
    Integrable (A.test φ z) μ ∧ ∑ j ∈ J, A.term z j = c * ∫ x, A.test φ z x ∂μ := by
  have h (x : X) : ∑ j ∈ J, ⟪(A.field j).op x (z x),z x⟫_ℝ = c * A.test φ z x := by
    by_cases hx : x ∈ Ω
    · simp only [test,field,weightOperator,dite_eq_left hx,← sum_inner,← sum_apply,
        ← map_sum,t.levi_sum hf hs,map_smul,smul_apply,real_inner_smul_left]
    · simp [test,field,weightOperator,hx]
  constructor
  · have hi := integrable_finsetSum J (fun j _ => A.integrable z j)
    refine (hi.const_mul c⁻¹).congr ?_
    filter_upwards with x
    simp only [h,inv_mul_cancel_left₀ hc.ne']
  · simp_rw [A.integral]
    rw [← integral_finsetSum _ (fun j _ => A.integrable z j)]
    simp_rw [h, integral_const_mul]

end ErrorPairing
end DivisorNeighborhoods.Trace
