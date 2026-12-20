module

public import Bridges.TraceOperatorV7

/-!
# The normal derivative in the Dirichlet problem of Lemma 2.3

In the boundary chart one direction is normal. Transfer both derivatives
of the test equation to products with the smooth coefficients. Tests
divided by the positive normal entry then isolate the missing second
derivative in the distribution sense, using only first derivatives
and second derivatives with at least one tangential direction.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor

open Set MeasureTheory Filter Divergence
open scoped Topology ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {B W : Set (Box r)}

variable {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {ψ : Box r → ℝ}

private theorem mul_test (ho : IsOpen B) {a : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B)
    (hW : W ⊆ B) (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ W) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (a * ψ) ∧ tsupport (a * ψ) ⊆ W ∧ HasCompactSupport (a * ψ) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,tsupport_mul_subset_right.trans hs,hc.mul_left⟩
  by_cases h : x ∈ B
  · exact (ha.contDiffAt (ho.mem_nhds h)).mul hψ.contDiffAt
  have hx : x ∉ tsupport (a * ψ) :=
    fun hx => h (hW (hs (tsupport_mul_subset_right hx)))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

/-- Dividing a compact test by the normal coefficient requires positivity
only on its open side. Its zero extension is smooth across the face. -/
theorem normal_test (i : Fin (r+1)) (ho : IsOpen W) (ha : ∀ p q, ContDiffOn ℝ ∞ (A p q) W)
    (hp : ∀ z ∈ W, (Matrix.of fun p q => A p q z).PosDef)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ W) (hc : HasCompactSupport ψ) :
    let φ := (A i i)⁻¹ * ψ
    ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ W ∧ HasCompactSupport φ ∧ A i i * φ = ψ := by
  have hn (z) (hz : z ∈ W) : A i i z ≠ 0 := (hp z hz).diag_pos.ne'
  obtain ⟨h₁,h₂,h₃⟩ := mul_test ho ((ha i i).inv hn) (Subset.refl W) hψ hs hc
  refine ⟨h₁,h₂,h₃,?_⟩
  funext z
  by_cases h : z ∈ W
  · rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,← mul_assoc,mul_inv_cancel₀ (hn z h),one_mul]
  have he : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hh => h (hs hh))
  simp only [Pi.mul_apply,he,mul_zero]

private theorem d_smooth {f : Box r → ℝ} (ho : IsOpen B)
    (hf : ContDiffOn ℝ ∞ f B) (q : Fin (r+1)) : ContDiffOn ℝ ∞ (partialR q f) B :=
  (hf.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem d_prod {f φ : Box r → ℝ} (ho : IsOpen B) (hf : ContDiffOn ℝ ∞ f B)
    (hφ : ContDiff ℝ ∞ φ) (p q : Fin (r+1)) {z : Box r} (hz : z ∈ B) :
    partialR p (partialR q (f * φ)) z =
      partialR p (fun y => f y * partialR q φ y) z +
      partialR p (partialR q f * φ) z := by
  have he : partialR q (f * φ) =ᶠ[𝓝 z]
      (fun y => f y * partialR q φ y + (partialR q f * φ) y) := by
    filter_upwards [ho.eventually_mem hz] with y hy
    have hfy := (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    simp only [partialR,fderiv_mul hfy (hφ.differentiable (by simp) y),Pi.mul_apply,
      add_apply,smul_apply,smul_eq_mul]
    ring
  have h₁ := ((hf.mul (d_smooth ho hφ.contDiffOn q)).contDiffAt
    (ho.mem_nhds hz)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (partialR q f * φ) z := (((d_smooth ho hf q).mul hφ.contDiffOn).contDiffAt
    (ho.mem_nhds hz)).differentiableAt (by simp)
  rw [partialR,he.fderiv_eq,fderiv_fun_add h₁ h₂,add_apply]
  rfl

/-- Transpose the product rule. Apart from the operator term, the tests
on the right use at most one derivative in the normal direction. -/
theorem normal_test_identity (i : Fin (r+1)) (ho : IsOpen B)
    (ha : ∀ p q, ContDiffOn ℝ ∞ (A p q) B) {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (he : A i i * φ = ψ) {z : Box r} (hz : z ∈ B) :
    partialR i (partialR i ψ) z = realOp A φ z +
      (∑ p, ∑ q, partialR p (partialR q (A p q) * φ) z) -
      ∑ p, ∑ q, if p = i ∧ q = i then 0 else partialR p (partialR q (A p q * φ)) z := by
  have hl (p : Fin (r+1)) : partialR p (fun y => ∑ q, A p q y * partialR q φ y) z =
      ∑ q, partialR p (fun y => A p q y * partialR q φ y) z := by
    have h (q : Fin (r+1)) (_ : q ∈ Finset.univ) :
        DifferentiableAt ℝ (fun y => A p q y * partialR q φ y) z :=
      (((ha p q).mul (d_smooth ho hφ.contDiffOn q)).contDiffAt
        (ho.mem_nhds hz)).differentiableAt (by simp)
    rw [partialR,fderiv_fun_sum h,sum_apply]
    rfl
  rw [realOp]
  simp_rw [hl]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  have hpair (p q : Fin (r+1)) :
      partialR p (fun y => A p q y * partialR q φ y) z +
          partialR p (partialR q (A p q) * φ) z -
          (if p = i ∧ q = i then 0 else partialR p (partialR q (A p q * φ)) z) =
        if p = i then (if q = i then partialR i (partialR i ψ) z else 0) else 0 := by
    rw [← d_prod ho (ha p q) hφ p q hz]
    by_cases h : p = i
    · subst p
      by_cases h' : q = i
      · subst q
        simp [he]
      · simp [h']
    · simp [h]
  simp_rw [hpair]
  simp


private theorem d_test (p : Fin (r+1)) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ W) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (partialR p ψ) ∧ tsupport (partialR p ψ) ⊆ W ∧ HasCompactSupport (partialR p ψ) := by
  have h : tsupport (partialR p ψ) ⊆ tsupport ψ := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro z hz
    apply tsupport_fderiv_subset ℝ
    apply subset_tsupport
    intro h
    apply hz
    rw [partialR,h]
    rfl
  exact ⟨(hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,h.trans hs,
    hc.of_isClosed_subset (isClosed_tsupport _) h⟩

private theorem pair_int {v : Box r → ℝ} (hv : ContinuousOn v B)
    (hW : W ⊆ B) (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ W) (hc : HasCompactSupport ψ) :
    Integrable (fun z => v z * ψ z) (volume.restrict B) := by
  have h : Function.support (fun z => v z * ψ z) ⊆ tsupport ψ := by
    intro z hz
    apply subset_tsupport
    intro hh
    exact hz (by change v z * ψ z = 0; rw [hh,mul_zero])
  exact ((integrableOn_iff_integrable_of_support_subset (μ := volume) h).mp
    (((hv.mono (hs.trans hW)).mul hψ.continuous.continuousOn).integrableOn_compact hc)).integrableOn

private theorem sum_int {a : Fin (r+1) → Fin (r+1) → Box r → ℝ}
    (h : ∀ p q, Integrable (a p q) (volume.restrict B)) :
    Integrable (fun z => ∑ p, ∑ q, a p q z) (volume.restrict B) ∧
    (∫ z in B, ∑ p, ∑ q, a p q z) = ∑ p, ∑ q, ∫ z in B, a p q z := by
  have h' (p : Fin (r+1)) : Integrable (fun z => ∑ q, a p q z) (volume.restrict B) :=
    integrable_finsetSum _ (fun q _ => h p q)
  refine ⟨integrable_finsetSum _ (fun p _ => h' p),?_⟩
  rw [integral_finsetSum _ (fun p _ => h' p)]
  exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ (fun q _ => h p q)

/-- Recover the missing second derivative as a distributional limit on
the open side W. The functionals d₁ and d₂ represent the known weak jets.
No test of the second normal derivative is required in the hypotheses. -/
theorem normal_pair_limit (i : Fin (r+1)) (ho : IsOpen B) (hW : W ⊆ B) (hw : IsOpen W)
    (ha : ∀ p q, ContDiffOn ℝ ∞ (A p q) B)
    (hp : ∀ z ∈ W, (Matrix.of fun p q => A p q z).PosDef)
    (v : ℕ → Box r → ℝ) (hv : ∀ a, ContinuousOn (v a) B)
    (G : Box r → ℝ)
    (hG : ∀ φ, ContDiff ℝ ∞ φ → tsupport φ ⊆ W → HasCompactSupport φ →
      Tendsto (fun a => ∫ z in B, v a z * realOp A φ z) atTop (𝓝 (∫ z in B, G z * φ z)))
    (d₁ : Fin (r+1) → (Box r → ℝ) → ℝ)
    (d₂ : Fin (r+1) → Fin (r+1) → (Box r → ℝ) → ℝ)
    (h₁ : ∀ p φ, ContDiff ℝ ∞ φ → tsupport φ ⊆ W → HasCompactSupport φ →
      Tendsto (fun a => ∫ z in B, v a z * partialR p φ z) atTop (𝓝 (-d₁ p φ)))
    (h₂ : ∀ p q, ¬ (p = i ∧ q = i) → ∀ φ, ContDiff ℝ ∞ φ → tsupport φ ⊆ W →
      HasCompactSupport φ →
      Tendsto (fun a => ∫ z in B, v a z * partialR p (partialR q φ) z) atTop (𝓝 (d₂ p q φ)))
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ W) (hc : HasCompactSupport ψ) :
    let φ := (A i i)⁻¹ * ψ
    Tendsto (fun a => ∫ z in B, v a z * partialR i (partialR i ψ) z) atTop
      (𝓝 ((∫ z in B, G z * φ z) - (∑ p, ∑ q, d₁ p (partialR q (A p q) * φ)) -
        ∑ p, ∑ q, if p = i ∧ q = i then 0 else d₂ p q (A p q * φ))) := by
  intro φ
  obtain ⟨hφ,hφs,hφc,he⟩ := normal_test i hw (fun p q => (ha p q).mono hW) hp hψ hs hc
  let f := fun p q => partialR p (partialR q (A p q) * φ)
  let g := fun p q => if p = i ∧ q = i then (0 : Box r → ℝ)
    else partialR p (partialR q (A p q * φ))
  have hf (p q) := mul_test ho (d_smooth ho (ha p q) q) hW hφ hφs hφc
  have hg (p q) := mul_test ho (ha p q) hW hφ hφs hφc
  have ht₁ : Tendsto (fun a => ∑ p, ∑ q, ∫ z in B, v a z * f p q z) atTop
      (𝓝 (∑ p, ∑ q, -d₁ p (partialR q (A p q) * φ))) := by
    refine tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_
    exact h₁ p _ (hf p q).1 (hf p q).2.1 (hf p q).2.2
  have ht₂ : Tendsto (fun a => ∑ p, ∑ q, ∫ z in B, v a z * g p q z) atTop
      (𝓝 (∑ p, ∑ q, if p = i ∧ q = i then 0 else d₂ p q (A p q * φ))) := by
    refine tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_
    by_cases h : p = i ∧ q = i
    · simp [g,h]
    · simp only [g,ite_eq_right h]
      exact h₂ p q h _ (hg p q).1 (hg p q).2.1 (hg p q).2.2
  have hlim := ((hG φ hφ hφs hφc).add ht₁).sub ht₂
  simp only [Finset.sum_neg_distrib,← sub_eq_add_neg] at hlim
  refine hlim.congr' (Eventually.of_forall fun a => ?_)
  have hf' (p q) : Integrable (fun z => v a z * f p q z) (volume.restrict B) := by
    obtain ⟨h,s,c⟩ := d_test p (hf p q).1 (hf p q).2.1 (hf p q).2.2
    exact pair_int (hv a) hW h s c
  have hg' (p q) : Integrable (fun z => v a z * g p q z) (volume.restrict B) := by
    by_cases h : p = i ∧ q = i
    · simp [g,h]
    simp only [g,ite_eq_right h]
    obtain ⟨h',s,c⟩ := d_test q (hg p q).1 (hg p q).2.1 (hg p q).2.2
    obtain ⟨h'',s',c'⟩ := d_test p h' s c
    exact pair_int (hv a) hW h'' s' c'
  have hi : Integrable (fun z => v a z * partialR i (partialR i ψ) z) (volume.restrict B) := by
    obtain ⟨h,s,c⟩ := d_test i hψ hs hc
    obtain ⟨h',s',c'⟩ := d_test i h s c
    exact pair_int (hv a) hW h' s' c'
  obtain ⟨hF,hFe⟩ := sum_int hf'
  obtain ⟨hH,hHe⟩ := sum_int hg'
  have hh : (∫ z in B, v a z * realOp A φ z) =
      ∫ z in B, (v a z * partialR i (partialR i ψ) z -
        (∑ p, ∑ q, v a z * f p q z)) + (∑ p, ∑ q, v a z * g p q z) := by
    apply setIntegral_congr_fun ho.measurableSet
    intro z hz
    dsimp only
    rw [normal_test_identity i ho ha hφ he hz]
    simp only [mul_sub,mul_add,Finset.mul_sum,f,g,ite_apply,Pi.zero_apply]
    ring
  have hsub : Integrable (fun z => v a z * partialR i (partialR i ψ) z -
      (∑ p, ∑ q, v a z * f p q z)) (volume.restrict B) := hi.sub hF
  rw [hh,integral_add hsub hH,integral_sub hi hF,hFe,hHe]
  ring

end DivisorNeighborhoods.Trace.Tensor
