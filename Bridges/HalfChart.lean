module

public import ANNS.ChapterI.SmoothLocalInverse
public import ANNS.ChapterI.BoundaryDomainCharts

/-!
# Positive coordinates for sublevel sets

Replace one coordinate by t − u and scale all other coordinates by the
normal derivative at the center. The ambient real dimension is even,
so the determinant at the center is strictly positive for either sign
of that derivative. The sublevel set is the nonnegative half-space.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {m n : ℕ}

private theorem positive_det (hd : 2*m = n+1) (i : Fin (n+1))
    (L : Model n →L[ℝ] Model n) {c : ℝ} (hc : c ≠ 0)
    (hi : L (frame n i) i = c) (he : ∀ j, j ≠ i → ∀ v, L v j = c * v j) :
    0 < L.det := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := c • 1
  let d (j : Fin (n+1)) := L (frame n j) i / c
  have hd' : d i = 1 := by simp only [d,hi,div_self hc]
  have hM : LinearMap.toMatrix' L.toLinearMap = A.updateRow i (∑ j, d j • A j) := by
    ext j k
    rw [LinearMap.toMatrix'_apply,Matrix.updateRow_apply]
    change L (frame n k) j = _
    split
    · subst j
      simp [Finset.sum_apply,Pi.smul_apply,A,Matrix.one_apply,d,div_mul_cancel₀ _ hc]
    · rename_i hj
      simp [he j hj,A,Matrix.one_apply,frame,Pi.single_apply]
  change 0 < LinearMap.det L.toLinearMap
  rw [← LinearMap.det_toMatrix',hM,Matrix.det_updateRow_sum,hd',one_smul]
  unfold A
  rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,← hd,pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hc) _

theorem derivative_coordinate {F : Model n → Model n} {a : Model n}
    (hF : DifferentiableAt ℝ F a) (j : Fin (n+1)) (v : Model n) :
    fderiv ℝ F a v j = fderiv ℝ (fun y => F y j) a v := by
  let P : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  rw [show (fun y => F y j) = P ∘ F from rfl, fderiv_comp a P.differentiableAt hF,
    P.fderiv]
  rfl

theorem regular_axis {f : Model n → ℝ} {a : Model n} (hr : fderiv ℝ f a ≠ 0) :
    ∃ i, fderiv ℝ f a (frame n i) ≠ 0 := by
  by_contra! h
  apply hr
  have he : (fderiv ℝ f a).toLinearMap = 0 := by
    apply (Pi.basisFun ℝ (Fin (n+1))).ext
    intro i
    rw [Pi.basisFun_apply]
    exact h i
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun he v

theorem half_chart {f : Model n → ℝ} {V : Set (Model n)} {a : Model n} {t : ℝ}
    (hd : 2*m = n+1) (ho : IsOpen V) (ha : a ∈ V) (hf : ContDiffOn ℝ ∞ f V)
    (hr : fderiv ℝ f a ≠ 0) :
    ∃ (i : Fin (n+1)) (e : OpenPartialHomeomorph (Model n) (Model n)),
      a ∈ e.source ∧ e.source ⊆ V ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ (∀ y ∈ e.source, 0 < (fderiv ℝ e y).det) ∧
      (∀ y, e y i = t - f y) := by
  obtain ⟨i,hi⟩ := regular_axis hr
  let c := -fderiv ℝ f a (frame n i)
  have hc : c ≠ 0 := neg_ne_zero.mpr hi
  let F : Model n → Model n := fun y j => if j = i then t - f y else c * y j
  have hF : ContDiffOn ℝ ∞ F V := by
    rw [contDiffOn_pi]
    intro j
    by_cases he : j = i
    · simpa [F,he] using (contDiffOn_const (c := t)).sub hf
    · let P : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj j
      simpa [F,he,P] using (contDiffOn_const (c := c)).mul (P.contDiff.contDiffOn (s := V))
  have hfa := hF.contDiffAt (ho.mem_nhds ha)
  have hp : 0 < (fderiv ℝ F a).det := by
    apply positive_det hd i _ hc
    · rw [derivative_coordinate (hfa.differentiableAt (by simp)),
        show (fun y => F y i) = (fun y => t - f y) by funext y; simp [F]]
      change fderiv ℝ ((fun _ => t) - f) a (frame n i) = c
      rw [((hasFDerivAt_const (𝕜 := ℝ) t a).sub ((hf.contDiffAt
        (ho.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt).fderiv]
      simp [c]
    · intro j hj v
      let P : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj j
      rw [derivative_coordinate (hfa.differentiableAt (by simp)),
        show (fun y => F y j) = ⇑(c • P) by funext y; simp [F,hj,P],
        ContinuousLinearMap.fderiv]
      rfl
  have he := (ContinuousLinearMap.continuous_det.continuousAt.comp
    (hfa.continuousAt_fderiv (by simp))).eventually (lt_mem_nhds hp)
  obtain ⟨W,hW,hWo,haW⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds ha) he)
  have hs : W ⊆ V := fun y hy => (hW hy).1
  have hinv : (fderiv ℝ F a).IsInvertible := by
    have hu : IsUnit (LinearMap.det (fderiv ℝ F a).toLinearMap) := isUnit_iff_ne_zero.mpr hp.ne'
    exact ⟨(LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv,by ext v j; simp⟩
  obtain ⟨e,hae,hsub,heq,hfwd,hback⟩ :=
    ANNS.SmoothLocalInverse.exists_coordinates hWo (hF.mono hs) haW hinv
  refine ⟨i,e,hae,hsub.trans hs,hfwd,hback,?_,fun y => by simp [heq,F]⟩
  intro y hy
  rw [show (e : Model n → Model n) = F from funext heq]
  exact (hW (hsub hy)).2

end DivisorNeighborhoods.Kahler.Boundary
