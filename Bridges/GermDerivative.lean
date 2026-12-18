module

public import Bridges.Pull
public import Bridges.Leibniz

/-!
# Exterior derivative of locally finite sums of homogeneous forms

The relation uses a smooth germ, and records only the value of its
derivative at the base point. Projection to each degree proves uniqueness.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Exterior
open ANNS.ScalarExteriorProduct
open scoped Topology ContDiff DirectSum
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p q : ℕ}

open Filter

/-- A local expression as a finite sum of smooth ANNS forms, with
the value of its exterior derivative. -/
inductive GermD (x : E) : (E → Total E) → Total E → Prop
  | single {p : ℕ} {a : E → Piece E p} (ha : ContDiffAt ℝ ∞ a x) :
      GermD x (put ∘ a) (put (extDeriv a x))
  | sum {a b : E → Total E} {s t : Total E} (ha : GermD x a s) (hb : GermD x b t) :
      GermD x (a + b) (s + t)
  | localize {a b : E → Total E} {s : Total E} (ha : GermD x a s) (h : a =ᶠ[𝓝 x] b) :
      GermD x b s

namespace GermD
variable {x : E} {a b : E → Total E} {s t : Total E}

theorem smooth (ha : GermD x a s) (q : ℕ) : ContDiffAt ℝ ∞ (part q ∘ a) x := by
  induction ha with
  | @single p f hf =>
    by_cases h : p = q
    · subst q; simpa only [Function.comp_def,part_put] using
        (show ContDiffAt ℝ ∞ (fun y => f y) x from hf)
    · simp only [Function.comp_def,part_other h]
      exact contDiffAt_const
  | sum _ _ h k =>
    simp only [Function.comp_def,Pi.add_apply,map_add]
    exact h.add k
  | localize _ h ih => exact ih.congr_of_eventuallyEq (h.symm.fun_comp _)

theorem degree_zero (ha : GermD x a s) : part 0 s = 0 := by
  induction ha with
  | single _ => exact part_other (Nat.succ_ne_zero _) _
  | sum _ _ h k => rw [map_add,h,k,add_zero]
  | localize _ _ h => exact h

theorem constant_derivative (c : Piece E p) : extDeriv (fun _ => c) x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem degree (ha : GermD x a s) (q : ℕ) :
    part (q+1) s = extDeriv (part q ∘ a) x := by
  induction ha with
  | @single p f hf =>
    by_cases h : p = q
    · subst q; simp [Function.comp_def]
    · simp only [part_other (Nat.succ_ne_succ_iff.mpr h),Function.comp_def,part_other h]
      rw [constant_derivative]
  | sum hf hg h k =>
    rw [map_add,h,k,← extDeriv_add ((hf.smooth q).differentiableAt (by simp))
      ((hg.smooth q).differentiableAt (by simp))]
    simp [Function.comp_def,Pi.add_def]
  | localize _ h ih => exact ih.trans (h.fun_comp _).extDeriv_eq

theorem unique (ha : GermD x a s) (hb : GermD x a t) : s = t := by
  apply total_ext
  rintro (_ | q)
  · rw [ha.degree_zero,hb.degree_zero]
  · rw [ha.degree,hb.degree]

theorem constant (c : Piece E p) :
    GermD x (fun _ => put c) 0 := by
  have hc := single (a := fun _ : E => c) (x := x) contDiffAt_const
  simpa [constant_derivative,Function.comp_def] using hc

theorem zero : GermD x 0 0 := by
  simpa [Pi.zero_def] using constant (x := x) (0 : Piece E 0)

variable [FiniteDimensional ℝ E]

theorem one : GermD x 1 0 := constant (scalar 1)

theorem mul (ha : GermD x a s) (hb : GermD x b t) :
    GermD x (a * b) (s * b x + sign E (a x) * t) := by
  let : Ring (Total E) := inferInstance
  induction ha with
  | sum _ _ h k =>
    rw [add_mul,Pi.add_apply,map_add,add_mul,add_mul,add_add_add_comm]
    exact h.sum k
  | localize _ h ih =>
    rw [← h.eq_of_nhds]
    exact ih.localize (h.mul (EventuallyEq.refl _ _))
  | @single p f hf =>
    induction hb with
    | sum _ _ h k =>
      rw [mul_add,Pi.add_apply,mul_add,mul_add,add_add_add_comm]
      exact h.sum k
    | localize _ h ih =>
      rw [← h.eq_of_nhds]
      exact ih.localize ((EventuallyEq.refl _ _).mul h)
    | @single q g hg =>
      have hs : ContDiffAt ℝ ∞ (fun y => wedge (f y) (g y)) x :=
        by
          change ContDiffAt ℝ ∞ (fun y => wedgeRealCLM (f y) (g y)) x
          have hL : ContDiff ℝ ∞ (wedgeRealCLM (E := E) (p := p) (q := q)) :=
            ContinuousLinearMap.contDiff _
          exact (hL.contDiffAt.comp x hf).clm_apply hg
      have he := single hs
      rw [leibniz (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))] at he
      rw [Function.comp_apply,Function.comp_apply,sign_put,smul_mul_assoc]
      exact he.localize (Eventually.of_forall fun y => (put_mul (f y) (g y)).symm)

theorem smul (ha : GermD x a s) (c : ℂ) : GermD x (c • a) (c • s) := by
  let : Ring (Total E) := inferInstance
  have he := (constant (x := x) (scalar c)).mul ha
  rw [zero_mul,zero_add,put_scalar,AlgHom.commutes,← Algebra.smul_def] at he
  exact he.localize (Eventually.of_forall fun y => (Algebra.smul_def c (a y)).symm)

theorem neg (ha : GermD x a s) : GermD x (-a) (-s) := by
  rw [← neg_one_smul ℂ a,← neg_one_smul ℂ s]
  exact ha.smul (-1)

end GermD
end DivisorNeighborhoods.Exterior
