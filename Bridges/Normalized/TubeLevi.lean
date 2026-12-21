module

public import Bridges.Normalized.DiskBlend
public import Bridges.LectureLevi
public import ANNS.ChapterIII.UedaLeviProducts

/-!
# The Kähler potential along the selected elliptic curve

Translation in the elliptic coordinate preserves the Levi form.
On the curve the normal term only sees the value of the metric in the
chosen transverse equation, since the equation vanishes there.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.TubeLevi
open ANNS.ChapterIII ComplexTangent Hypersurface Wirtinger UedaLevi
open Kahler Exterior Coefficients Filter Complex
open scoped Manifold ContDiff Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4800

section Coordinates
variable {z : H 2} {f a w : H 2 → ℂ} {ρ g : H 2 → ℝ}

private theorem realC2 (hf : ContDiffAt ℂ ∞ f z) :
    ContDiffAt ℝ 2 f z := (hf.restrict_scalars ℝ).of_le (by simp)

private theorem squareC2 (hf : ContDiffAt ℂ ∞ f z) :
    ContDiffAt ℝ 2 (fun y => f y * conj (f y)) z :=
  (realC2 hf).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z (realC2 hf))

private theorem squareLevi (hf : ContDiffAt ℂ ∞ f z) (u v : H 2) :
    Levi.levi (fun y => f y * conj (f y)) z u v =
      fderiv ℂ f z u * conj (fderiv ℂ f z v) := by
  have h := realC2 hf
  have hc : ContDiffAt ℝ 2 (fun y => conj (f y)) z :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z h
  have hd := hf.differentiableAt (by simp)
  have he (u v : H 2) : Levi.levi f z u v = 0 := by
    apply Levi.levi_zero_Db
    filter_upwards [hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) |>.eventually (by simp)] with y hy
    exact Db_holomorphic (hy.differentiableAt one_ne_zero) _
  rw [levi_mul h hc,he,Levi.levi_conj h,he,Db_holomorphic hd,
    Db_conj (dx h),D_holomorphic hd,D_holomorphic hd]
  simp

private theorem transverseLevi (hw : ContDiffAt ℂ ∞ w z) (hg : ContDiffAt ℝ 2 g z)
    (hz : w z = 0) (u v : H 2) :
    Levi.levi (fun y => Hypersurface.lift g y * (w y * conj (w y))) z u v =
      (g z : ℂ) * (fderiv ℂ w z u * conj (fderiv ℂ w z v)) := by
  have hd := dx (realC2 hw)
  rw [levi_mul (smooth_lift hg) (squareC2 hw),squareLevi hw,
    D_mul hd (smooth_conj hd),db_mul hd (smooth_conj hd)]
  simp [hz,Hypersurface.lift]

private theorem normLift (a : H 2 → ℂ) (ρ : H 2 → ℝ) :
    Hypersurface.lift (fun y => ‖a y‖ ^ 2 + ρ y) = fun y => a y * conj (a y) + Hypersurface.lift ρ y := by
  funext y
  rw [Hypersurface.lift,ofReal_add,mul_comm,conj_mul',ofReal_pow]
  rfl

private theorem normForm (ha : ContDiffAt ℂ ∞ a z) (hρ : ContDiffAt ℝ 2 ρ z) (u v : H 2) :
    Hypersurface.form (fun y => ‖a y‖ ^ 2 + ρ y) z u v =
      fderiv ℂ a z u * conj (fderiv ℂ a z v) + Hypersurface.form ρ z u v := by
  rw [Hypersurface.form,normLift,levi_add (squareC2 ha) (smooth_lift hρ),squareLevi ha]
  rfl

private theorem chartPositive (ha : ContDiffAt ℂ ∞ a z) (hw : ContDiffAt ℂ ∞ w z)
    (hg : ContDiffAt ℝ 2 g z) (hz : w z = 0) (hp : 0 < g z)
    (hi : Function.Injective (fderiv ℂ (fun y => (a y,w y)) z)) :
    Positive (Connection.ddc (fun y => ‖a y‖ ^ 2 + g y * ‖w y‖ ^ 2) z) := by
  have hρ := hg.mul ((realC2 hw).norm_sq ℂ)
  have hs := ((realC2 ha).norm_sq ℂ).add hρ
  have he : Hypersurface.lift (fun y => g y * ‖w y‖ ^ 2) = fun y => Hypersurface.lift g y * (w y * conj (w y)) := by
    funext y
    rw [Hypersurface.lift,ofReal_mul,mul_comm (w y),conj_mul',ofReal_pow]
    rfl
  refine ⟨ddc_real hs,fun u hu => ?_⟩
  apply pos_of_mul_pos_right _ Real.pi_pos.le
  rw [← Lecture.levi_diagonal hs,normForm ha hρ,Hypersurface.form,he,transverseLevi hw hg hz,
    mul_comm (fderiv ℂ a z u),conj_mul',mul_comm (fderiv ℂ w z u),conj_mul']
  simp only [← ofReal_pow,← ofReal_mul,← ofReal_add,ofReal_re]
  have hne := (map_ne_zero_iff _ hi).mpr hu
  rw [((ha.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hw.differentiableAt (by simp)).hasFDerivAt).fderiv] at hne
  by_cases h : fderiv ℂ a z u = 0
  · have hw' : fderiv ℂ w z u ≠ 0 := fun hw' => hne (Prod.ext h hw')
    positivity
  · positivity

private theorem chartOverlap {b : H 2 → ℂ} (ha : ContDiffAt ℂ ∞ a z)
    (hb : ContDiffAt ℂ ∞ b z) (hρ : ContDiffAt ℝ 2 ρ z) {c : ℂ}
    (h : ∀ᶠ y in 𝓝 z, a y = b y + c) :
    Connection.ddc (fun y => ‖a y‖ ^ 2 + ρ y) z =
      Connection.ddc (fun y => ‖b y‖ ^ 2 + ρ y) z := by
  have hd : fderiv ℂ a z = fderiv ℂ b z :=
    ((show a =ᶠ[𝓝 z] fun y => b y + c from h).fderiv_eq).trans
      ((hb.differentiableAt (by simp)).hasFDerivAt.add_const c).fderiv
  have ha' := ((realC2 ha).norm_sq ℂ).add hρ
  have hb' := ((realC2 hb).norm_sq ℂ).add hρ
  apply ContinuousAlternatingMap.ext
  intro u
  have hv : u = ![u 0,u 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [Lecture.ddc_agrees ha',Lecture.ddc_agrees hb']
  apply congrArg ofReal
  apply mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero)
  rw [← (form_parts ha' _ _).2,← (form_parts hb' _ _).2,normForm ha hρ,normForm hb hρ,hd]

end Coordinates

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    {x : X} {a b w : X → ℂ} {g ρ : X → ℝ}

/-- Smoothness of the elliptic potential plus the global radius function. -/
theorem smooth (ha : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a x)
    (hρ : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ ρ x) :
    ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (fun y => ‖a y‖ ^ 2 + ρ y) x := by
  rw [contMDiffAt_iff]
  simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,Set.range_id,
    contDiffWithinAt_univ]
  exact ⟨(ha.continuousAt.norm.pow 2).add hρ.continuousAt,
    (((Coordinates.scalar_pull ha).restrict_scalars ℝ).norm_sq ℂ).add
      (Coordinates.smooth_pull hρ)⟩

/-- Local lifts of the elliptic projection differ by a period.
Their contributions to the closed form agree exactly. -/
theorem overlap (ha : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a x)
    (hb : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ b x)
    (hρ : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ ρ x) {c : ℂ}
    (h : ∀ᶠ y in 𝓝 x, a y = b y + c) :
    levi (H 2) (fun y => ‖a y‖ ^ 2 + ρ y) x =
      levi (H 2) (fun y => ‖b y‖ ^ 2 + ρ y) x :=
  chartOverlap (Coordinates.scalar_pull ha) (Coordinates.scalar_pull hb)
    ((Coordinates.smooth_pull hρ).of_le (by simp)) (c := c)
    (Coordinates.pull_eventually (H 2) x h)

/-- At a point of the curve the elliptic summand detects the tangential
direction and the metric term detects the transverse direction. -/
theorem positive (ha : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a x)
    (hw : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w x)
    (hg : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ g x) (hz : w x = 0) (hp : 0 < g x)
    (hi : Function.Injective (mfderiv 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) (fun y => (a y,w y)) x)) :
    Positive (levi (H 2) (fun y => ‖a y‖ ^ 2 + g y * ‖w y‖ ^ 2) x) := by
  have haa := Coordinates.scalar_pull ha
  have hww := Coordinates.scalar_pull hw
  have hae : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y => (a y,w y)) x := by
    rw [contMDiffAt_iff]
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,Set.range_id,
      contDiffWithinAt_univ]
    exact ⟨ha.continuousAt.prodMk_nhds hw.continuousAt,haa.prodMk hww⟩
  refine chartPositive haa hww ((Coordinates.smooth_pull hg).of_le (by simp)) ?_ ?_ ?_
  · simpa only [Function.comp_apply,(chartAt (H 2) x).left_inv (mem_chart_source (H 2) x)] using hz
  · simpa only [Function.comp_apply,(chartAt (H 2) x).left_inv (mem_chart_source (H 2) x)] using hp
  · rw [(hae.mdifferentiableAt (by simp)).mfderiv] at hi
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
      Set.range_id,fderivWithin_univ] at hi
    exact hi

open Family Family.Tubes

private def factor (a s w : ℂ) : ℝ :=
  ‖(scale a s : ℂ) * (1 + coeff a s * w)‖ ^ 2

private theorem factor_smooth (s : annulus)
    (ha : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a x)
    (hw : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w x) :
    ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (fun y => factor (a y) s (w y)) x := by
  have hi : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ × ℂ) ∞ (fun y => (a y,w y)) x :=
    (Patching.real_smooth ha).prodMk_space (Patching.real_smooth hw)
  have hg : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => factor p.1 s p.2) (a x,w x) := by
    have he : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.1,(s : ℂ))) (a x,w x) :=
      contDiffAt_fst.prodMk contDiffAt_const
    have hc := (coeff_smooth (a x) s).comp (a x,w x) he
    have hs := Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((scale_smooth (a x) s).comp (a x,w x) he)
    exact (hs.mul (contDiffAt_const.add (hc.mul contDiffAt_snd))).norm_sq ℂ
  exact hg.comp_contMDiffAt (f := fun y => (a y,w y)) hi

private theorem factor_pos (a : ℂ) (s : annulus) : 0 < factor a s 0 := by
  have hs : 0 < scale a s := lt_of_lt_of_le (by norm_num) (scale_bound a s)
  simp only [factor,mul_zero,add_zero,mul_one,Complex.norm_real,Real.norm_of_nonneg hs.le]
  exact pow_pos hs _

private theorem factor_eq (a s w : ℂ) : ‖normal a s w‖ ^ 2 = factor a s w * ‖w‖ ^ 2 := by
  have h : normal a s w = ((scale a s : ℂ) * (1 + coeff a s * w)) * w := by
    unfold Family.Tubes.normal
    ring
  rw [h,norm_mul,mul_pow,factor]

/-- The squared norm is smooth even at the zero section. -/
theorem radius_smooth (s : annulus)
    (ha : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a x)
    (hw : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w x)
    (hρ : ∀ᶠ y in 𝓝 x, ρ y = ‖normal (a y) s (w y)‖ ^ 2) :
    ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ ρ x := by
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (w x) := contDiffAt_id.norm_sq ℂ
  apply ((factor_smooth s ha hw).mul
    (hn.comp_contMDiffAt (Patching.real_smooth hw))).congr_of_eventuallyEq
  filter_upwards [hρ] with y hy using hy.trans (factor_eq _ _ _)

theorem potential_smooth (s : annulus)
    (ha : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a x)
    (hw : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w x)
    (hρ : ∀ᶠ y in 𝓝 x, ρ y = ‖normal (a y) s (w y)‖ ^ 2) :
    ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (fun y => ‖a y‖ ^ 2 + ρ y) x :=
  smooth ha (radius_smooth s ha hw hρ)

/-- Apply the computation along the zero section to the actual strip coordinate. -/
theorem potential_positive (s : annulus)
    (ha : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ a x)
    (hw : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w x)
    (hρ : ∀ᶠ y in 𝓝 x, ρ y = ‖normal (a y) s (w y)‖ ^ 2)
    (hz : w x = 0)
    (hi : Function.Injective (mfderiv 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) (fun y => (a y,w y)) x)) :
    Positive (levi (H 2) (fun y => ‖a y‖ ^ 2 + ρ y) x) := by
  have he : (fun y => ‖a y‖ ^ 2 + ρ y) =ᶠ[𝓝 x]
      fun y => ‖a y‖ ^ 2 + factor (a y) s (w y) * ‖w y‖ ^ 2 := by
    filter_upwards [hρ] with y hy
    rw [hy,factor_eq]
  have hc : localFn (H 2) (fun y => ‖a y‖ ^ 2 + ρ y) x =ᶠ[𝓝 (chartAt (H 2) x x)]
      localFn (H 2) (fun y => ‖a y‖ ^ 2 + factor (a y) s (w y) * ‖w y‖ ^ 2) x :=
    Coordinates.pull_eventually (H 2) x he
  rw [levi,Connection.ddc_congr hc]
  exact positive ha hw (factor_smooth s ha hw) hz (by rw [hz]; exact factor_pos _ _) hi

end DivisorNeighborhoods.Gamma.TubeLevi
