module

public import Bridges.Normalized.MarkedBasis
public import Mathlib.Analysis.Complex.OpenMapping

/-!
# A common transverse disc for the family in §3

For the gluing transition we need openness in the parameter and the transverse
variable together. Completing the square factors it through the product of the
identity and the complex squaring map.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family

def annulus : TopologicalSpace.Opens ℂ :=
  ⟨{s | (3 : ℝ) / 4 < ‖s‖ ∧ ‖s‖ < 5 / 4},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

def disc : Set ℂ := Metric.ball 0 (1 / 4)

def poly (s : annulus) (w : ℂ) : ℂ := (s : ℂ) * w + w ^ 2

theorem circular (z : Circle) : (z : ℂ) ∈ annulus := by
  change (3 : ℝ) / 4 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 5 / 4
  norm_num

private theorem factor_ne (s : annulus) {x y : ℂ} (hx : x ∈ disc) (hy : y ∈ disc) :
    (s : ℂ) + (x + y) ≠ 0 := by
  have hs : (3 : ℝ) / 4 < ‖(s : ℂ)‖ := s.property.1
  simp only [disc, Metric.mem_ball, dist_zero_right] at hx hy
  intro h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hs
  linarith [norm_add_le x y]

theorem inj (s : annulus) : Set.InjOn (poly s) disc := by
  intro x hx y hy h
  have he : (x - y) * ((s : ℂ) + (x + y)) = 0 := by
    rw [show (x - y) * ((s : ℂ) + (x + y)) = poly s x - poly s y by unfold poly; ring,
      h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (factor_ne s hx hy))

theorem deriv_poly (s : annulus) (w : ℂ) : deriv (poly s) w = (s : ℂ) + (w + w) := by
  have hd : HasDerivAt (poly s) ((s : ℂ) + (w + w)) w := by
    unfold poly
    simpa only [sq, mul_one, one_mul] using! (((hasDerivAt_id' w).const_mul (s : ℂ)).add
      ((hasDerivAt_id' w).mul (hasDerivAt_id' w)))
  exact hd.deriv

theorem regular (s : annulus) (w : ℂ) (hw : w ∈ disc) : deriv (poly s) w ≠ 0 := by
  rw [deriv_poly]
  exact factor_ne s hw hw

private def shift (h : annulus → ℂ) (hh : Continuous h) :
    (annulus × ℂ) ≃ₜ (annulus × ℂ) where
  toFun p := (p.1, p.2 + h p.1)
  invFun p := (p.1, p.2 - h p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem joint_open : IsOpenMap (fun p : annulus × ↥disc => (p.1, poly p.1 p.2.val)) := by
  let a := shift (fun s => (s : ℂ) / 2) (by fun_prop)
  let b := shift (fun s => -((s : ℂ) / 2) ^ 2) (by fun_prop)
  have h₁ : IsOpenMap (fun p : annulus × ↥disc => (p.1, p.2.val)) :=
    IsOpenMap.id.prodMap (show IsOpen disc from Metric.isOpen_ball).isOpenMap_subtypeVal
  have h₂ : IsOpenMap (fun p : annulus × ℂ => (p.1, p.2 ^ 2)) :=
    IsOpenMap.id.prodMap (Complex.isOpenQuotientMap_pow 2).isOpenMap
  convert b.isOpenMap.comp (h₂.comp (a.isOpenMap.comp h₁)) using 1
  funext p
  refine Prod.ext rfl ?_
  change (p.1 : ℂ) * p.2.val + p.2.val ^ 2 =
    (p.2.val + (p.1 : ℂ) / 2) ^ 2 + -((p.1 : ℂ) / 2) ^ 2
  ring

end DivisorNeighborhoods.Gamma.Family
