module
public import Bridges.DiscSubharmonic
public import Bridges.LectureLevi

/-!
# Holomorphic discs and the Levi form

For a smooth real function, its Laplacian on a holomorphic disc
is the Levi form in the direction of the derivative of the disc,
with the normalization of version 7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Disc
open ANNS.OneVariable Filter _root_.Metric Set Real InnerProductSpace MeasureTheory
open ANNS.ChapterIII ComplexTangent Lecture Kahler Coefficients Complex
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℂ → E} {z : ℂ}

/-- The second derivative chain rule, including the acceleration of
the parameterized curve. -/
theorem second_comp (hf : ContDiffAt ℝ 2 f (g z)) (hg : ContDiffAt ℝ 2 g z) (u v : ℂ) :
    second (f ∘ g) z u v =
      fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z u v) +
        second f (g z) (fderiv ℝ g z u) (fderiv ℝ g z v) := by
  have hg' := hg.differentiableAt (by simp)
  have hd := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hd' := ((hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 z]
      fun y => ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y) := by
    filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp)),
      hg.eventually (by simp)] with y hy hy'
    exact fderiv_comp _ (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))
  unfold second
  rw [he.fderiv_eq,((hd.comp z hg'.hasFDerivAt).clm_comp hd').fderiv]
  rfl

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → ℝ} {g : ℂ → E} {z : ℂ}

theorem disc_lap (hf : ContDiffAt ℝ 2 f (g z)) (hg : AnalyticAt ℂ g z) :
    lap (f ∘ g) z = 4 * Real.pi * thetaEntry (Connection.ddc f (g z)) (fderiv ℂ g z 1) := by
  have h := hg.harmonicAt
  have hz := h.2.self_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply] at hz
  change fderiv ℝ (fderiv ℝ g) z 1 1 + fderiv ℝ (fderiv ℝ g) z I I = 0 at hz
  have hc : fderiv ℂ g z I = I • fderiv ℂ g z 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  rw [lap,second_comp hf h.1,second_comp hf h.1,add_add_add_comm,← map_add,hz,
    map_zero,zero_add,(hg.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars',hc,thetaEntry,Kahler.ddc_eval hf,
    Complex.ofReal_re,smul_smul,Complex.I_mul_I,neg_smul,one_smul,map_neg,sub_neg_eq_add]
  unfold second
  field_simp
  ring

/-- With the ANNS convention, the limit is exactly the diagonal
value of the Wirtinger Hessian, with no remaining constant. -/
theorem levi_as_average {n : ℕ} {u : H n → ℝ} {γ : ℂ → H n}
    (hf : ContDiffAt ℝ 2 u (γ z)) (hg : AnalyticAt ℂ γ z) :
    Tendsto (fun r : ℝ => (circleAverage (u ∘ γ) z r - u (γ z)) / r^2) (𝓝[>] 0)
      (𝓝 (Hypersurface.form u (γ z) (fderiv ℂ γ z 1) (fderiv ℂ γ z 1)).re) := by
  have ht := defect_limit (hf.comp z hg.harmonicAt.1)
  rw [disc_lap hf hg,show ∀ a : ℝ, 4 * Real.pi * a / 4 = Real.pi * a from fun _ => by ring] at ht
  rw [levi_diagonal hf]
  exact ht

end DivisorNeighborhoods.Disc
