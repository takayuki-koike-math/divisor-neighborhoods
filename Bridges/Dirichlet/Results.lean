module

public import Bridges.Dirichlet.IntegralSum
public import Bridges.Dirichlet.Intrinsic

/-! # The local and global integral conclusions of Lemmas 2.3 and 2.2 -/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor

open ANNS.ChapterIII ComplexTangent Kahler Set MeasureTheory
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}

/-- The weighted L² assertion and inequality on Ω ∩ V, with the
error density integrated over the same open set as the square. -/
def LocalResult (μ : Measure X) (κ : Kahler.Form (H n) Ω) (a : forms n Ω)
    (V : TopologicalSpace.Opens X) (φ e : X → ℝ) : Prop :=
  (∀ R : Reader κ, MemLp (fun x => Real.sqrt (φ x) • R.extend a x) 2
    (μ.restrict ((Ω : Set X) ∩ (V : Set X)))) ∧
  IntegrableOn (fun x => φ x * extendScalar Ω (traceIntegrand κ.toBackground
    (LinearEquiv.refl ℂ (H n)) a.val a.val) x) ((Ω : Set X) ∩ (V : Set X)) μ ∧
  IntegrableOn e ((Ω : Set X) ∩ (V : Set X)) μ ∧
  -(∫ x in (Ω : Set X) ∩ (V : Set X), e x ∂μ) ≤
    ∫ x in (Ω : Set X) ∩ (V : Set X), φ x * extendScalar Ω (traceIntegrand κ.toBackground
      (LinearEquiv.refl ℂ (H n)) a.val a.val) x ∂μ

/-- The unweighted L² assertion and nonnegative integral on Ω. -/
def GlobalResult (μ : Measure X) (κ : Kahler.Form (H n) Ω) (a : forms n Ω) : Prop :=
  (∀ R : Reader κ, MemLp (R.extend a) 2 (μ.restrict (Ω : Set X))) ∧
  IntegrableOn (extendScalar Ω (traceIntegrand κ.toBackground
    (LinearEquiv.refl ℂ (H n)) a.val a.val)) (Ω : Set X) μ ∧
  0 ≤ ∫ x in (Ω : Set X), extendScalar Ω (traceIntegrand κ.toBackground
    (LinearEquiv.refl ℂ (H n)) a.val a.val) x ∂μ

variable [OpensMeasurableSpace X] {μ : Measure X}

theorem local_result (R : Reader κ) (hn : 2 ≤ n) (a : forms n Ω)
    {V : TopologicalSpace.Opens X} {φ e : X → ℝ}
    (hp : ∀ x, 0 ≤ φ x) (hm : Measurable φ) (hs : tsupport φ ⊆ (V : Set X))
    (hi : IntegrableOn e ((Ω : Set X) ∩ (V : Set X)) μ)
    (h : Estimate μ (R.extend a) φ (∫ x in (Ω : Set X) ∩ (V : Set X), e x ∂μ)) :
    LocalResult μ κ a V φ e := by
  obtain ⟨hL,hT,hB⟩ := h
  simp only [wedge, R.square_extend hn] at hT hB
  refine ⟨fun S => ?_, hT.integrableOn, hi, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm
      (hm.sqrt.aestronglyMeasurable.smul (S.extend_measurable a).aestronglyMeasurable)).mpr
    change Integrable (fun x => ‖Real.sqrt (φ x) • S.extend a x‖ ^ 2)
      (μ.restrict ((Ω : Set X) ∩ (V : Set X)))
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp _),
      S.norm_sq_extend hn]
    simp only [R.norm_sq_extend hn] at hL
    exact hL.integrableOn
  · refine hB.trans_eq ?_
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases hΩ : x ∈ Ω
    · have hz : φ x = 0 := by
        by_contra hnz
        exact hx ⟨hΩ, hs (subset_tsupport φ hnz)⟩
      rw [hz, zero_mul]
    · simp [extendScalar, hΩ]

theorem global_result (R : Reader κ) (hn : 2 ≤ n) (a : forms n Ω)
    (h : Estimate μ (R.extend a) (fun _ => 1) 0) :
    GlobalResult μ κ a := by
  obtain ⟨hL,hT,hB⟩ := h
  simp only [one_mul, R.norm_sq_extend hn] at hL
  simp only [one_mul, neg_zero, wedge, R.square_extend hn] at hT hB
  refine ⟨fun S => ?_, hT.integrableOn, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (S.extend_measurable a).aestronglyMeasurable).mpr
    simp only [S.norm_sq_extend hn]
    exact hL.integrableOn
  · refine hB.trans_eq ?_
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change x ∉ Ω at hx
    rw [extendScalar, dite_eq_right hx]

end DivisorNeighborhoods.Trace.Tensor
