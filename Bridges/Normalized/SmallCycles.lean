module

public import Bridges.Normalized.GammaExample

/-!
# Small cycles of the quadratic holonomy for Theorem 1.2(3)

Impose Ueda's §5.4 product estimate one radius at a time in the
Baire argument of v7. For a non-root parameter, remove the trivial
fixed point from the equation for a positive iterate. Its remaining
roots have product of modulus |λ^m − 1|.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Polynomial Set

/-- A strict small-divisor condition at one prescribed scale. -/
def smallSet (ε : ℝ) : Set Circle :=
  {z | 0 < ε ∧ ∃ m : ℕ, 0 < m ∧ ‖(z : ℂ) ^ m - 1‖ < (ε / 2 ^ m) ^ (2 ^ m - 1 : ℕ)}

theorem small_open {ε : ℝ} (he : 0 < ε) : IsOpen (smallSet ε) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨_,m,hm,hz⟩
  refine ⟨{y | ‖(y : ℂ) ^ m - 1‖ < (ε / 2 ^ m) ^ (2 ^ m - 1 : ℕ)},
    fun _ hy => ⟨he,m,hm,hy⟩,isOpen_lt (by fun_prop) continuous_const,hz⟩

theorem small_root {ε : ℝ} (he : 0 < ε) {z : Circle} (hz : RootParameter z) :
    z ∈ smallSet ε := by
  obtain ⟨m,hm,hz⟩ := hz
  refine ⟨he,m,hm,?_⟩
  rw [← Circle.coe_pow,hz,Circle.coe_one,sub_self,norm_zero]
  positivity

private theorem orbit_factor (z : Circle) (m : ℕ) :
    ∃ P : ℂ[X], P.Monic ∧ P * X = iteratePoly z m ∧ P.eval 0 = (z : ℂ) ^ m := by
  induction m with
  | zero => exact ⟨1,monic_one,by simp [iteratePoly],by simp⟩
  | succ m ih =>
    obtain ⟨P,hP,hX,hc⟩ := ih
    have hi : (iteratePoly z m).Monic := hX ▸ hP.mul monic_X
    have hd : (C (z : ℂ)).degree < (iteratePoly z m).degree := by
      apply degree_lt_degree
      rw [natDegree_C,iteratePoly_degree]
      positivity
    refine ⟨P * (C (z : ℂ) + iteratePoly z m),hP.mul (hi.add_of_right hd),?_,?_⟩
    · have hstep : iteratePoly z (m+1) = (quadratic z).comp (iteratePoly z m) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep,quadratic,add_comp,mul_comp,C_comp,X_comp,pow_comp,X_comp,← hX]
      ring
    · rw [eval_mul,hc,eval_add,eval_C,← hX,eval_mul,eval_X,mul_zero,add_zero,pow_succ]

private theorem product_lower {r : ℝ} (hr : 0 ≤ r) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, r ≤ ‖x‖) : r ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.prod_cons,norm_mul]
    exact mul_le_mul (hs _ (Multiset.mem_cons_self _ _))
      (ih fun y hy => hs _ (Multiset.mem_cons_of_mem hy)) (by positivity) (norm_nonneg _)

private theorem short_periodic_point {z : Circle} (hz : ¬ RootParameter z)
    {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (hs : ‖(z : ℂ) ^ m - 1‖ < r ^ (2 ^ m - 1 : ℕ)) :
    ∃ x : ℂ, x ≠ 0 ∧ (holonomy z)^[m] x = x ∧ ‖x‖ < r := by
  obtain ⟨P,hP,hX,hc⟩ := orbit_factor z m
  have hd := iteratePoly_degree z m
  rw [← hX,natDegree_mul_X hP.ne_zero] at hd
  have hl : (1 : ℂ[X]).natDegree < P.natDegree := by
    rw [natDegree_one]
    have := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hm.ne'
    omega
  let Q := P - 1
  have hQ : Q.Monic := hP.sub_of_left (degree_lt_degree hl)
  have hsp := IsAlgClosed.splits Q
  have hcard : Q.roots.card = 2 ^ m - 1 := by
    rw [← hsp.natDegree_eq_card_roots,natDegree_sub_eq_left_of_natDegree_lt hl,← hd]
    simp
  have hp : ‖Q.roots.prod‖ < r ^ Q.roots.card := by
    have hprod := hsp.coeff_zero_eq_prod_roots_of_monic hQ
    rw [coeff_zero_eq_eval_zero] at hprod
    have hval : Q.eval 0 = (z : ℂ) ^ m - 1 := by rw [show Q = P - 1 from rfl,eval_sub,hc,eval_one]
    rw [← hval,hprod,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← hcard] at hs
    exact hs
  obtain ⟨x,hx,hlt⟩ : ∃ x ∈ Q.roots, ‖x‖ < r := by
    by_contra! h
    exact hp.not_ge (product_lower hr.le Q.roots h)
  have hv : Q.eval x = 0 := (mem_roots hQ.ne_zero).mp hx
  rw [show Q = P - 1 from rfl,eval_sub,eval_one,sub_eq_zero] at hv
  refine ⟨x,?_,?_,hlt⟩
  · intro he
    rw [he,hc] at hv
    exact hz ⟨m,hm,Subtype.ext (by simpa using hv)⟩
  · rw [← iteratePoly_eval,← hX,eval_mul,hv,one_mul,eval_X]

/-- A whole nonzero periodic orbit fits in the prescribed disk.
A return time suffices. We need neither the least period nor a
normal form at the periodic point. -/
theorem small_cycle {z : Circle} (hz : ¬ RootParameter z) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hs : z ∈ smallSet ε) :
    ∃ (m : ℕ) (x : ℂ), 0 < m ∧ x ≠ 0 ∧ (holonomy z)^[m] x = x ∧
      ∀ j : ℕ, j ≤ m → ‖(holonomy z)^[j] x‖ < ε := by
  obtain ⟨_,m,hm,hs⟩ := hs
  obtain ⟨x,hx,hfix,hsmall⟩ := short_periodic_point hz hm (by positivity) hs
  refine ⟨m,x,hm,hx,hfix,?_⟩
  have hbound (j : ℕ) (hj : j ≤ m) : 2 ^ j * ‖x‖ < ε := by
    have h : ‖x‖ * 2 ^ m < ε := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)).mp hsmall
    rw [mul_comm] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) (norm_nonneg x)) h
  intro j hj
  apply lt_of_le_of_lt _ (hbound j hj)
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    let u := (holonomy z)^[j] x
    have hu : ‖u‖ ≤ 1 := (ih hj').trans ((hbound j hj').le.trans he')
    rw [Function.iterate_succ_apply',holonomy]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Circle.norm_coe,one_mul,norm_pow,pow_two,pow_succ',mul_assoc]
    exact (show ‖u‖ + ‖u‖ * ‖u‖ ≤ 2 * ‖u‖ by nlinarith [norm_nonneg u]).trans
      (mul_le_mul_of_nonneg_left (ih hj') (by norm_num))

end DivisorNeighborhoods.Gamma.Family.Tubes
