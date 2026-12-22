module

public import Bridges.TraceTensorSpaceV7

/-! # Summing the weighted Hessian estimates in §2 -/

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

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}

def wedge (z : Fiber n) : ℝ := (contract z)^2 - ‖z‖^2

/-- Both densities must be integrable before taking the difference
of their integrals. The real number b is the integrated error. -/
structure Estimate (μ : Measure X) (z : X → Fiber n) (φ : X → ℝ) (b : ℝ) : Prop where
  norm : Integrable (fun x => φ x * ‖z x‖^2) μ
  top : Integrable (fun x => φ x * wedge (z x)) μ
  bound : -b ≤ ∫ x, φ x * wedge (z x) ∂μ

private theorem weighted_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : X → ℝ} (hp : ∀ x, 0 ≤ φ x) {z : X → E} (A : Lp E 2 μ)
    (ha : ⇑A =ᵐ[μ] fun x => Real.sqrt (φ x) • z x) :
    Integrable (fun x => φ x * ‖z x‖^2) μ ∧ ‖A‖^2 = ∫ x, φ x * ‖z x‖^2 ∂μ := by
  have he : (fun x => ⟪A x,A x⟫_ℝ) =ᵐ[μ] fun x => φ x * ‖z x‖^2 := by
    filter_upwards [ha] with x hx
    rw [real_inner_self_eq_norm_sq,hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hp x)]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) A A).congr he,?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae he

theorem estimate_of_patch {z : X → Fiber n} {φ : X → ℝ} (hp : ∀ x, 0 ≤ φ x)
    {b : ℝ} (A : Space μ n) (ha : ⇑A =ᵐ[μ] fun x => Real.sqrt (φ x) • z x)
    (hb : -b ≤ square (trace μ n) A) : Estimate μ z φ b := by
  obtain ⟨hi,he⟩ := weighted_norm hp A ha
  have ht : ⇑(trace μ n A) =ᵐ[μ] fun x => Real.sqrt (φ x) • contract (z x) := by
    filter_upwards [trace_ae μ A,ha] with x hx hy
    rw [hx,hy,map_smul]
  obtain ⟨hj,hf⟩ := weighted_norm hp (trace μ n A) ht
  have eq : (fun x => φ x * wedge (z x)) =
      fun x => φ x * ‖contract (z x)‖^2 - φ x * ‖z x‖^2 := by
    ext x
    rw [wedge,mul_sub,Real.norm_eq_abs,sq_abs]
  refine ⟨hi,?_,?_⟩
  · rw [eq]
    exact hj.sub hi
  rw [eq,integral_sub hj hi,← he,← hf]
  exact hb

private theorem add_weights {ι : Type*} (J : Finset ι) {c : ℝ} (hc : 0 < c)
    {ψ : ι → X → ℝ} {φ g : X → ℝ}
    (h : ∀ x, (∑ j ∈ J, ψ j x) * g x = c * (φ x * g x))
    (hi : ∀ j ∈ J, Integrable (fun x => ψ j x * g x) μ) :
    Integrable (fun x => φ x * g x) μ ∧
    (∑ j ∈ J, ∫ x, ψ j x * g x ∂μ) = c * ∫ x, φ x * g x ∂μ := by
  constructor
  · refine ((integrable_finsetSum J hi).const_mul c⁻¹).congr ?_
    filter_upwards with x
    simp only [← Finset.sum_mul,h,inv_mul_cancel_left₀ hc.ne']
  · rw [← integral_finsetSum _ hi,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [← Finset.sum_mul,h])

theorem estimate_sum {ι : Type*} (J : Finset ι) {c : ℝ} (hc : 0 < c)
    {ψ : ι → X → ℝ} {φ : X → ℝ} {z : X → Fiber n} {b : ι → ℝ} {B : ℝ}
    (hs : ∀ x, z x ≠ 0 → ∑ j ∈ J, ψ j x = c * φ x)
    (he : ∑ j ∈ J, b j = c * B) (hp : ∀ j, Estimate μ z (ψ j) (b j)) :
    Estimate μ z φ B := by
  have eq (g : Fiber n → ℝ) (h0 : g 0 = 0) (x : X) :
      (∑ j ∈ J, ψ j x) * g (z x) = c * (φ x * g (z x)) := by
    by_cases hx : z x = 0
    · simp [hx,h0]
    rw [hs x hx,mul_assoc]
  obtain ⟨hi,_⟩ := add_weights J hc (φ := φ) (g := fun x => ‖z x‖^2)
    (eq (fun v => ‖v‖^2) (by simp)) (fun j _ => (hp j).norm)
  obtain ⟨hj,ht⟩ := add_weights J hc (φ := φ) (g := fun x => wedge (z x))
    (eq wedge (by simp [wedge])) (fun j _ => (hp j).top)
  refine ⟨hi,hj,(mul_le_mul_iff_right₀ hc).mp ?_⟩
  rw [mul_neg,← he,← ht,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun j _ => (hp j).bound

end DivisorNeighborhoods.Trace.Tensor
