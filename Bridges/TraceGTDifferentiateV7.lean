module

public import Bridges.TraceGTRieszV7

/-!
# Differentiating the weak equation in Lemma 2.3

The first tangential derivative solves the same divergence-form equation
on a smaller half ball with an explicit square-integrable right hand side.
All products involving the coefficients are localized to the original ball.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model
open _root_.Metric
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ}
local notation "B" => Metric.ball p R
local notation "μB" => volume.restrict (Metric.ball p R)
local notation "S" => Metric.ball p (R/4)

/-- New load after one differentiation. Here `d` is the derivative of
the old load, `q` the gradient, and `w` the Hessian on the positive side. -/
def differentiatedLoad (A : Fin (r+1) → Fin (r+1) → Box r → ℝ) (t : Fin (r+1))
    (d : Box r → ℝ) (q : Fin (r+1) → Box r → ℝ)
    (w : Fin (r+1) → Fin (r+1) → Box r → ℝ) : Box r → ℝ :=
  fun z => d z - ∑ j, ∑ k,
    (partialR t (A j k) z * w j k z + partialR k (partialR t (A j k)) z * q j z)

private theorem smooth_deriv {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin (r+1)) :
    ContDiff ℝ ∞ (partialR j φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem coeff_deriv {a : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B) (j : Fin (r+1)) :
    ContDiffOn ℝ ∞ (partialR j a) B :=
  (ha.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem smooth_mul {a φ : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B) : ContDiff ℝ ∞ (a * φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ B
  · exact (ha.contDiffAt (isOpen_ball.mem_nhds h)).mul hφ.contDiffAt
  have hx : x ∉ tsupport (a * φ) := fun hx => h (hs (tsupport_mul_subset_right hx))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem local_sq {f : Box r → ℝ} (hf : ContDiff ℝ ∞ f) : MemLp f 2 μB :=
  (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr
    (((hf.continuous.continuousOn.pow 2).integrableOn_compact
      (isCompact_closedBall p R)).mono_set ball_subset_closedBall)

private theorem mixed_symm (j k : Fin (r+1)) {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    partialR j (partialR k φ) = partialR k (partialR j φ) := by
  funext x
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  let e := Pi.basisFun ℝ (Fin (r+1))
  have hd' (l : Fin (r+1)) :
      fderiv ℝ (partialR l φ) x = (fderiv ℝ (fderiv ℝ φ) x).flip (e l) := by
    unfold partialR
    rw [fderiv_clm_apply hd (differentiableAt_const (e l))]
    simp
  change fderiv ℝ (partialR k φ) x (e j) = fderiv ℝ (partialR j φ) x (e k)
  rw [hd' k,hd' j]
  exact ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

private theorem prod_rule {a φ : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B)
    (hφ : ContDiff ℝ ∞ φ) (j : Fin (r+1)) {z : Box r} (hz : z ∈ B) :
    partialR j (a * φ) z = a z * partialR j φ z + φ z * partialR j a z := by
  have h := (ha.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  simp only [partialR,fderiv_mul h (hφ.differentiable (by simp) z),add_apply,
    smul_apply,smul_eq_mul]

private theorem coeff_memLp {a f : Box r → ℝ} (hr : 0 < R)
    (ha : ContDiffOn ℝ ∞ a B) (hf : MemLp f 2 μB) :
    MemLp (fun z => a z * f z) 2 (volume.restrict S) := by
  have hS : closedBall p (R/4) ⊆ B := closedBall_subset_ball (by linarith)
  have hs : S ⊆ B := ball_subset_closedBall.trans hS
  obtain ⟨M,hM⟩ := (isCompact_closedBall p (R/4)).exists_bound_of_continuousOn
    (ha.continuousOn.mono hS)
  have hm := hf.mono_measure (Measure.restrict_mono_set volume hs)
  apply (hm.norm.const_mul M).mono'
  · exact ((ha.continuousOn.mono hs).aestronglyMeasurable measurableSet_ball).mul
      hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM z (ball_subset_closedBall hz)) (norm_nonneg _)

/-- The correction uses first and second derivatives of the coefficients
only on a compact subset of the chart. -/
theorem differentiatedLoad_memLp
    (H : HalfBallProblem i p R A g v u) (t : Fin (r+1))
    {d : Box r → ℝ} {q : Fin (r+1) → Box r → ℝ}
    {w : Fin (r+1) → Fin (r+1) → Box r → ℝ}
    (hd : MemLp d 2 μB) (hq : ∀ j, MemLp (q j) 2 μB) (hw : ∀ j k, MemLp (w j k) 2 μB) :
    MemLp (differentiatedLoad A t d q w) 2 (volume.restrict S) := by
  have hs : S ⊆ B := ball_subset_ball (by linarith [H.radius])
  refine (hd.mono_measure (Measure.restrict_mono_set volume hs)).sub
    (memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => ?_)
  have ha := coeff_deriv (H.coeff j k) t
  exact (coeff_memLp H.radius ha (hw j k)).add (coeff_memLp H.radius (coeff_deriv ha k) (hq j))

private theorem int_double (f : Fin (r+1) → Fin (r+1) → Box r → ℝ)
    (hf : ∀ j k, Integrable (f j k) μB) :
    (∫ z in B, ∑ j, ∑ k, f j k z) = ∑ j, ∑ k, ∫ z in B, f j k z := by
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hf j k))]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun k _ => hf j k)

private theorem op_pair {f φ : Box r → ℝ} (hf : MemLp f 2 μB)
    (ha : ∀ j k, ContDiffOn ℝ ∞ (A j k) B)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B) :
    (∫ z in B, f z * realOp A φ z) =
      ∑ j, ∑ k, ∫ z in B, f z * partialR j (A j k * partialR k φ) z := by
  have h (j k) := smooth_mul (ha j k) (smooth_deriv hφ k)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  rw [← int_double (fun j k z => f z * partialR j (A j k * partialR k φ) z)
    (fun j k => hf.integrable_mul (local_sq (smooth_deriv (h j k) j)))]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  simp only [realOp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hd (k) (_ : k ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => A j k y * partialR k φ y) z :=
    (h j k).differentiable (by simp) z
  rw [partialR,fderiv_fun_sum hd,sum_apply,Finset.mul_sum]
  rfl


private theorem correction_integrable {a φ : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B)
    (k : Fin (r+1)) (q w : Lp ℝ 2 μB)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ B) :
    Integrable (fun z => (a z * w z + partialR k a z * q z) * φ z) μB := by
  have h := ((Lp.memLp w).integrable_mul (local_sq (smooth_mul ha hφ hs))).add
    ((Lp.memLp q).integrable_mul (local_sq (smooth_mul (coeff_deriv ha k) hφ hs)))
  apply h.congr
  filter_upwards with z
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

private theorem pair_integrable {f ψ : Box r → ℝ} (hf : MemLp f 2 μB)
    (hψ : ContDiff ℝ ∞ ψ) : Integrable (fun z => f z * ψ z) μB :=
  hf.integrable_mul (local_sq hψ)

private theorem plus_integrable {f g : Box r → ℝ} (hf : Integrable f μB)
    (hg : Integrable g μB) : Integrable (fun z => f z + g z) μB := hf.add hg

/-- The commutator calculation for a single entry of the coefficient
matrix. Both integrations by parts are on compactly supported tests. -/
private theorem entry_pair (t j k : Fin (r+1))
    {a : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B)
    {b q w : Lp ℝ 2 μB}
    (hb : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ B →
      (∫ z in B, u z * partialR t ψ z) = -(∫ z in B, b z * ψ z))
    (hq : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ B →
      (∫ z in B, u z * partialR j ψ z) = -(∫ z in B, q z * ψ z))
    (hw : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ S ∩ {z | 0 < z i} →
      HasCompactSupport ψ →
      (∫ z in B, u z * partialR j (partialR k ψ) z) = ∫ z in B, w z * ψ z)
    {φ : Box r → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ S ∩ {z | 0 < z i}) (hs' : tsupport φ ⊆ B)
    (hc : HasCompactSupport φ) :
    (∫ z in B, b z * partialR j (a * partialR k φ) z) +
        (∫ z in B, u z * partialR j (a * partialR k (partialR t φ)) z) =
      -(∫ z in B, (partialR t a z * w z + partialR k (partialR t a) z * q z) * φ z) := by
  have h₁ := smooth_mul ha (smooth_deriv hφ k) ((tsupport_fderiv_apply_subset ℝ _).trans hs')
  have hs₁ : tsupport (a * partialR k φ) ⊆ B :=
    tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans hs')
  have h₂ := smooth_mul ha (smooth_deriv (smooth_deriv hφ t) k)
    ((tsupport_fderiv_apply_subset ℝ _).trans ((tsupport_fderiv_apply_subset ℝ _).trans hs'))
  have hs₂ : tsupport (a * partialR k (partialR t φ)) ⊆ B :=
    tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans
      ((tsupport_fderiv_apply_subset ℝ _).trans hs'))
  have h₃ := smooth_mul (coeff_deriv ha t) hφ hs'
  have hs₃ : tsupport (partialR t a * φ) ⊆ B := tsupport_mul_subset_right.trans hs'
  have e₁ := hb _ (smooth_deriv h₁ j) ((tsupport_fderiv_apply_subset ℝ _).trans hs₁)
  rw [mixed_symm t j h₁,hq _ (smooth_deriv h₁ t)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs₁)] at e₁
  have e₂ := hw _ h₃ (tsupport_mul_subset_right.trans hs) hc.mul_left
  rw [hq _ (smooth_deriv h₃ k) ((tsupport_fderiv_apply_subset ℝ _).trans hs₃)] at e₂
  rw [← neg_inj.mp e₁,hq _ h₂ hs₂]
  have e :
      (∫ z in B, q z * partialR t (a * partialR k φ) z) +
          (∫ z in B, (partialR t a z * w z + partialR k (partialR t a) z * q z) * φ z) =
        (∫ z in B, q z * (a * partialR k (partialR t φ)) z) +
          ((∫ z in B, q z * partialR k (partialR t a * φ) z) +
           (∫ z in B, w z * (partialR t a * φ) z)) := by
    rw [← integral_add (pair_integrable (Lp.memLp q) (smooth_deriv h₁ t))
        (correction_integrable (coeff_deriv ha t) k q w hφ hs'),
      ← integral_add (pair_integrable (Lp.memLp q) (smooth_deriv h₃ k))
        (pair_integrable (Lp.memLp w) h₃),
      ← integral_add (pair_integrable (Lp.memLp q) h₂)
        (plus_integrable (pair_integrable (Lp.memLp q) (smooth_deriv h₃ k))
          (pair_integrable (Lp.memLp w) h₃)) ]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    simp only [prod_rule ha (smooth_deriv hφ k) t hz,
      prod_rule (coeff_deriv ha t) hφ k hz,mixed_symm t k hφ,Pi.mul_apply]
    ring
  linarith


/-- The differentiated equation with the gradient, Hessian, and derivative
of the original load represented by fixed L² functions. Only the positive
side is used for the latter two identities. -/
theorem differentiated_equation
    (H : HalfBallProblem i p R A g v u) (t : Fin (r+1))
    {b d : Lp ℝ 2 μB} {q : Fin (r+1) → Lp ℝ 2 μB}
    {w : Fin (r+1) → Fin (r+1) → Lp ℝ 2 μB}
    (hb : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ B →
      (∫ z in B, u z * partialR t ψ z) = -(∫ z in B, b z * ψ z))
    (hq : ∀ j, ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ B →
      (∫ z in B, u z * partialR j ψ z) = -(∫ z in B, q j z * ψ z))
    (hw : ∀ j k, ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ S ∩ {z | 0 < z i} →
      HasCompactSupport ψ →
      (∫ z in B, u z * partialR j (partialR k ψ) z) = ∫ z in B, w j k z * ψ z)
    (hd : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ S ∩ {z | 0 < z i} →
      HasCompactSupport ψ →
      (∫ z in B, g z * partialR t ψ z) = -(∫ z in B, d z * ψ z))
    (φ : Box r → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ S ∩ {z | 0 < z i}) (hc : HasCompactSupport φ) :
    (∫ z in B, b z * realOp A φ z) =
      ∫ z in B, differentiatedLoad A t d (fun j => q j) (fun j k => w j k) z * φ z := by
  have hs' : tsupport φ ⊆ B ∩ {z | 0 < z i} :=
    fun _ hz => ⟨ball_subset_ball (by linarith [H.radius]) (hs hz).1,(hs hz).2⟩
  have hB := hs'.trans inter_subset_left
  let F (j k : Fin (r+1)) (z : Box r) :=
    (partialR t (A j k) z * w j k z + partialR k (partialR t (A j k)) z * q j z) * φ z
  have hF (j k) : Integrable (F j k) μB :=
    correction_integrable (coeff_deriv (H.coeff j k) t) k (q j) (w j k) hφ hB
  have hsum : Integrable (fun z => ∑ j, ∑ k, F j k z) μB :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hF j k
  have hφ' := smooth_deriv hφ t
  have hs'' : tsupport (partialR t φ) ⊆ B ∩ {z | 0 < z i} :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs'
  obtain ⟨y,hy,_⟩ := H.scalar_limit
  have hu : MemLp u 2 μB := (Lp.memLp y).ae_eq hy
  have e : (∫ z in B, b z * realOp A φ z) + (∫ z in B, u z * realOp A (partialR t φ) z) =
      -(∫ z in B, ∑ j, ∑ k, F j k z) := by
    rw [op_pair (Lp.memLp b) H.coeff hφ hB,op_pair hu H.coeff hφ' (hs''.trans inter_subset_left),
      int_double F hF,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => entry_pair t j k (H.coeff j k) hb (hq j)
      (hw j k) hφ hs hB hc
  rw [H.dual_limit _ hφ' hs'' (hc.fderiv_apply ℝ _),hd φ hφ hs hc] at e
  simp only [differentiatedLoad,sub_mul,Finset.sum_mul]
  rw [integral_sub (pair_integrable (Lp.memLp d) hφ) hsum]
  linarith


/-- Iteration step for a tangential direction. The weak derivative of the
load need only be known on the smaller positive half ball. -/
theorem differentiated_load_exists
    (H : HalfBallProblem i p R A g v u) (t : Fin (r+1)) {b : Lp ℝ 2 μB}
    (hb : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ B →
      (∫ z in B, u z * partialR t ψ z) = -(∫ z in B, b z * ψ z))
    (h2 : ∀ j k, ∃ w : Lp ℝ 2 μB, ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ →
      tsupport ψ ⊆ S ∩ {z | 0 < z i} → HasCompactSupport ψ →
      (∫ z in B, u z * partialR j (partialR k ψ) z) = ∫ z in B, w z * ψ z)
    (hgt : ∃ d : Lp ℝ 2 μB, ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ →
      tsupport ψ ⊆ S ∩ {z | 0 < z i} → HasCompactSupport ψ →
      (∫ z in B, g z * partialR t ψ z) = -(∫ z in B, d z * ψ z)) :
    ∃ l : Box r → ℝ, MemLp l 2 (volume.restrict S) ∧
      ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ S ∩ {z | 0 < z i} →
        HasCompactSupport φ →
        (∫ z in B, b z * realOp A φ z) = ∫ z in B, l z * φ z := by
  choose q hq using H.weak_partial
  choose w hw using h2
  obtain ⟨d,hd⟩ := hgt
  exact ⟨differentiatedLoad A t d (fun j => q j) (fun j k => w j k),
    H.differentiatedLoad_memLp t (Lp.memLp d) (fun j => Lp.memLp (q j))
      (fun j k => Lp.memLp (w j k)),
    H.differentiated_equation t hb (fun j => (hq j).2.2) hw hd⟩

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
