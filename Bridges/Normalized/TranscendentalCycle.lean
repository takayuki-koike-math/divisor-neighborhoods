module

public import Bridges.Normalized.GammaExample

/-!
# Multipliers of nonzero cycles for the quadratic germ of §3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open Set
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4600

private theorem tc_extend {R : Type} [CommRing R] [IsDomain R]
    {L : Type} [Field L] [Algebra R L] [Module.IsTorsionFree R L]
    [Algebra.IsAlgebraic R L] (g : R →+* ℂ) (hg : Function.Injective g) :
    ∃ φ : L →+* ℂ, ∀ a : R, φ (algebraMap R L a) = g a := by
  let := g.toAlgebra
  let : Module.IsTorsionFree R ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let φ : L →ₐ[R] ℂ := IsAlgClosed.lift
  exact ⟨φ.toRingHom,φ.commutes⟩

/-- Rescale a transcendence basis containing the parameter and extend the
resulting embedding of the polynomial algebra. No continuity is asserted. -/
private theorem tc_rescale {z : ℂ} (hz : Transcendental ℚ z) :
    ∃ φ : ℂ →+* ℂ, φ z = 100 * z := by
  have hind : AlgebraicIndepOn ℚ id ({z} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨z,rfl⟩ : ({z} : Set ℂ))).mpr hz
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset hind
  let e := hb.1.aevalEquiv
  let m : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ :=
    MvPolynomial.aeval fun i => 100 * MvPolynomial.X i
  let n : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ :=
    MvPolynomial.aeval fun i => MvPolynomial.C (1 / 100 : ℚ) * MvPolynomial.X i
  have hnm : n.comp m = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,m,MvPolynomial.aeval_X,map_mul,map_ofNat,
      n,AlgHom.id_apply, ← mul_assoc]
    have h : (100 : MvPolynomial t ℚ) * MvPolynomial.C (1 / 100 : ℚ) = 1 := by
      rw [← map_ofNat (MvPolynomial.C (σ := t) (R := ℚ)) 100,← map_mul]
      norm_num
    rw [h,one_mul]
  have hmi : Function.Injective m :=
    (show Function.LeftInverse n m from fun p =>
      DFunLike.congr_fun hnm p).injective
  let R := Algebra.adjoin ℚ (range (Subtype.val : t → ℂ))
  let g : R →ₐ[ℚ] ℂ := R.val.comp (e.toAlgHom.comp (m.comp e.symm.toAlgHom))
  have hg : Function.Injective g := Subtype.val_injective.comp
    (e.injective.comp (hmi.comp e.symm.injective))
  let := hb.isAlgebraic
  obtain ⟨φ,hφ⟩ := tc_extend (L := ℂ) g.toRingHom hg
  let i : t := ⟨z,ht rfl⟩
  have hi : (e (MvPolynomial.X i) : ℂ) = z := by
    change MvPolynomial.aeval (R := ℚ) Subtype.val (MvPolynomial.X i) = z
    exact MvPolynomial.aeval_X _ _
  refine ⟨φ,?_⟩
  have h := hφ (e (MvPolynomial.X i))
  change φ (e (MvPolynomial.X i) : ℂ) =
    (e (m (e.symm (e (MvPolynomial.X i)))) : ℂ) at h
  rw [e.symm_apply_apply,show m (MvPolynomial.X i) = 100 * MvPolynomial.X i from
    MvPolynomial.aeval_X _ _,map_mul,map_ofNat,Subalgebra.coe_mul,show ((100 : R) : ℂ) = 100 from map_ofNat R.val _,hi] at h
  exact h

private def quad (a x : ℂ) := a * x + x ^ 2

private theorem quad_semiconj (φ : ℂ →+* ℂ) (a : ℂ) :
    Function.Semiconj φ (quad a) (quad (φ a)) := by
  intro x
  simp [quad]

private theorem quad_deriv (a x : ℂ) : HasDerivAt (quad a) (a + 2 * x) x := by
  have h := ((hasDerivAt_id' x).const_mul a).add ((hasDerivAt_id' x).pow 2)
  change HasDerivAt (quad a) _ x at h
  simpa using h

private theorem deriv_steps (a x : ℂ) (n : ℕ) :
    deriv ((quad a)^[n + 1]) x = (a + 2 * (quad a)^[n] x) * deriv ((quad a)^[n]) x := by
  have h : Differentiable ℂ (quad a) := fun y => (quad_deriv a y).differentiableAt
  rw [Function.iterate_succ']
  exact ((quad_deriv a _).comp x ((h.iterate n x).hasDerivAt)).deriv

/-- The derivative is transported algebraically, via the chain rule for
the iterates of the polynomial. -/
private theorem map_deriv_steps (φ : ℂ →+* ℂ) (a x : ℂ) (n : ℕ) :
    φ (deriv ((quad a)^[n]) x) = deriv ((quad (φ a))^[n]) (φ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [deriv_steps,deriv_steps,map_mul,map_add,map_mul,map_ofNat,
      (quad_semiconj φ a).iterate_right n x,ih]

private theorem quad_large {a x : ℂ} {m : ℕ} (hm : 0 < m)
    (hp : Function.IsPeriodicPt (quad a) m x) : ‖x‖ ≤ ‖a‖ + 1 := by
  by_contra! h
  have grow (y : ℂ) (hy : ‖x‖ ≤ ‖y‖) : ‖y‖ < ‖quad a y‖ := by
    have hk : 1 < ‖a + y‖ := by
      have hl := norm_sub_norm_le y (-a)
      rw [norm_neg,sub_neg_eq_add,add_comm y] at hl
      linarith
    rw [show quad a y = (a + y) * y by unfold quad; ring,norm_mul]
    exact lt_mul_of_one_lt_left (by linarith [norm_nonneg a]) hk
  have hi (n : ℕ) : ‖x‖ < ‖(quad a)^[n+1] x‖ := by
    induction n with
    | zero => exact grow _ le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (grow _ ih.le)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact (hi n).ne (congrArg norm hp).symm

private theorem quad_small {a x : ℂ} {m : ℕ} (hm : 0 < m) (hx : x ≠ 0)
    (hp : Function.IsPeriodicPt (quad a) m x) : 1 ≤ ‖a‖ + ‖x‖ := by
  by_contra! h
  have shrink (y : ℂ) (hy : ‖y‖ ≤ ‖x‖) : ‖quad a y‖ < ‖x‖ := by
    have hk : ‖a + y‖ < 1 := by linarith [norm_add_le a y]
    rw [show quad a y = (a + y) * y by unfold quad; ring,norm_mul]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hk)
  have hi (n : ℕ) : ‖(quad a)^[n+1] x‖ < ‖x‖ := by
    induction n with
    | zero => exact shrink _ le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact shrink _ ih.le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact (hi n).ne (congrArg norm hp)

private theorem quad_expand {a x : ℂ} {m : ℕ} (hm : 0 < m) (hx : x ≠ 0)
    (hp : Function.IsPeriodicPt (quad a) m x)
    (ha : ‖a‖ = 100 ∨ ‖a‖ = 100⁻¹) : 1 < ‖a + 2 * x‖ := by
  rcases ha with ha|ha
  · have h := norm_sub_le ((a + 2 * x)^2) (4 * quad a x)
    rw [show (a + 2 * x)^2 - 4 * quad a x = a^2 by unfold quad; ring,
      norm_pow,norm_pow,norm_mul,ha] at h
    norm_num at h
    by_contra! hn
    nlinarith [quad_large hm hp.apply,norm_nonneg (a + 2 * x)]
  · have h := norm_sub_le (a + 2 * x) a
    rw [add_sub_cancel_left, norm_mul] at h
    norm_num at h
    linarith [quad_small hm hx hp]

private theorem quad_multiplier {a x : ℂ} {m : ℕ} (hm : 0 < m) (hx : x ≠ 0)
    (hp : Function.IsPeriodicPt (quad a) m x)
    (ha : ‖a‖ = 100 ∨ ‖a‖ = 100⁻¹) :
    1 < ‖deriv ((quad a)^[m]) x‖ := by
  have hz (n : ℕ) : (quad a)^[n] 0 = 0 := Function.iterate_fixed (by simp [quad]) n
  have hn (n : ℕ) : (quad a)^[n] x ≠ 0 := fun h =>
    hx ((hp.iterate n).eq_of_apply_eq (show Function.IsPeriodicPt ((quad a)^[n]) 1 0
      from hz n) hm Nat.one_pos (h.trans (hz n).symm))
  have hi (n : ℕ) : 1 < ‖deriv ((quad a)^[n+1]) x‖ := by
    induction n with
    | zero => simpa [(quad_deriv a x).deriv] using quad_expand hm hx hp ha
    | succ n ih =>
      rw [deriv_steps,norm_mul]
      exact one_lt_mul_of_lt_of_le (quad_expand hm (hn _) (hp.apply_iterate _) ha) ih.le
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [he]
  exact hi n

/-- A nonzero cycle cannot be neutral at a transcendental parameter of
the unit circle. Transport the two reciprocal multipliers simultaneously
to parameters of moduli 100 and 1/100, where both are expanding. -/
theorem cycle_non_neutral {z : Circle} (hz : Transcendental ℚ (z : ℂ))
    {m : ℕ} (hm : 0 < m) {x : ℂ} (hx : x ≠ 0) (hp : (holonomy z)^[m] x = x) :
    ‖deriv ((holonomy z)^[m]) x‖ ≠ 1 := by
  obtain ⟨φ,hφ⟩ := tc_rescale hz
  let ψ : ℂ →+* ℂ := φ.comp (starRingEnd ℂ)
  have hp' : Function.IsPeriodicPt (quad z) m x := hp
  have hu : ‖φ z‖ = 100 := by rw [hφ,norm_mul]; simp
  have hv : ‖ψ z‖ = 100⁻¹ := by
    have he : φ z * ψ z = 1 := by
      change φ z * φ (conj (z : ℂ)) = 1
      rw [← map_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      simp
    have h := congrArg norm he
    rw [norm_mul,hu,norm_one] at h
    linarith
  let d := deriv ((quad z)^[m]) x
  have large (g : ℂ →+* ℂ) (hg : ‖g z‖ = 100 ∨ ‖g z‖ = 100⁻¹) : 1 < ‖g d‖ := by
    unfold d
    rw [map_deriv_steps]
    exact quad_multiplier hm ((map_ne_zero g).mpr hx) (hp'.map (quad_semiconj g _)) hg
  intro hd
  have he : φ d * ψ d = 1 := by
    change φ d * φ (conj d) = 1
    rw [← map_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖d‖ = 1 from hd]
    simp
  have h := congrArg norm he
  rw [norm_mul,norm_one] at h
  exact (one_lt_mul_of_lt_of_le (large φ (.inl hu)) (large ψ (.inr hv)).le).ne h.symm

end DivisorNeighborhoods.Gamma.Family.Tubes
