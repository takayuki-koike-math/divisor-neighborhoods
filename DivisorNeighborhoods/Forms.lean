module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Basic.Real.Basic

/-!
# The integrations by parts in §4

Multiplication is the wedge product in the total algebra of forms.
Parity acts by (-1)^k in degree k. We use only the indicated identities.
-/

@[expose] public section

namespace DivisorNeighborhoods.Forms

variable {A : Type*} [Ring A]

structure Calculus (A : Type*) [Ring A] where
  parity : A →+* A
  d : A →+ A
  dc : A →+ A
  d_mul (a b : A) : d (a * b) = d a * b + parity a * d b
  dc_mul (a b : A) : dc (a * b) = dc a * b + parity a * dc b
  d_sq (a : A) : d (d a) = 0
  dc_sq (a : A) : dc (dc a) = 0
  anti (a : A) : dc (d a) = -d (dc a)
  dc_odd (a : A) : parity (dc a) = -dc (parity a)

namespace Calculus

variable (D : Calculus A)

def ddc (a : A) : A := D.d (D.dc a)

theorem d_ddc (a : A) : D.d (D.ddc a) = 0 := D.d_sq _

theorem dc_ddc (a : A) : D.dc (D.ddc a) = 0 := by
  rw [ddc, D.anti, D.dc_sq, map_zero, neg_zero]

theorem ddc_mul_closed {a b : A} (hd : D.d b = 0) (hc : D.dc b = 0) :
    D.ddc (a * b) = D.ddc a * b := by
  rw [ddc, D.dc_mul, hc, mul_zero, add_zero, D.d_mul, hd, mul_zero, add_zero, ddc]

/-- Chain rule with the negative argument s − ψ in (4.10). -/
theorem first_cutoff {ψ χ χ₁ χ₂ : A}
    (hc : D.dc χ = -(χ₁ * D.dc ψ)) (hd : D.d χ₁ = -(χ₂ * D.d ψ))
    (he : D.parity χ₁ = χ₁) :
    D.ddc χ = χ₂ * (D.d ψ * D.dc ψ) - χ₁ * D.ddc ψ := by
  rw [ddc, hc, map_neg, D.d_mul, hd, he, neg_mul, mul_assoc, neg_add_rev,
    neg_neg, add_comm, sub_eq_add_neg, ddc]

/-- The positive argument ψ − s in (4.15). -/
theorem second_cutoff {ψ κ κ₁ κ₂ : A}
    (hc : D.dc κ = κ₁ * D.dc ψ) (hd : D.d κ₁ = κ₂ * D.d ψ)
    (he : D.parity κ₁ = κ₁) :
    D.ddc κ = κ₂ * (D.d ψ * D.dc ψ) + κ₁ * D.ddc ψ := by
  rw [ddc, hc, D.d_mul, hd, he, mul_assoc, ddc]

/-- The κ′ term vanishes at the first differentiation by alternation. -/
theorem dc_band {ψ κ κ₁ : A} (hκ : D.parity κ = κ)
    (hc : D.dc κ = κ₁ * D.dc ψ)
    (hxy : D.dc ψ * D.d ψ = -(D.d ψ * D.dc ψ))
    (hyy : D.dc ψ * D.dc ψ = 0)
    (hθ : D.ddc ψ * D.dc ψ = D.dc ψ * D.ddc ψ) :
    D.dc (κ * (D.d ψ * D.dc ψ)) = -(κ * (D.dc ψ * D.ddc ψ)) := by
  have hz : D.dc ψ * (D.d ψ * D.dc ψ) = 0 := by
    rw [← mul_assoc, hxy, neg_mul, mul_assoc, hyy, mul_zero, neg_zero]
  rw [D.dc_mul, hc, mul_assoc, hz, mul_zero, zero_add, hκ, D.dc_mul, D.anti,
    D.dc_sq, mul_zero, add_zero, neg_mul, mul_neg]
  rw [← hθ, ddc]

/-- Equation (4.13). Both surviving terms have a curvature factor. -/
theorem band_identity {ψ κ κ₁ : A} (hκ : D.parity κ = κ)
    (hc : D.dc κ = κ₁ * D.dc ψ) (hd : D.d κ = κ₁ * D.d ψ)
    (hxy : D.dc ψ * D.d ψ = -(D.d ψ * D.dc ψ))
    (hyy : D.dc ψ * D.dc ψ = 0)
    (hθ : D.ddc ψ * D.dc ψ = D.dc ψ * D.ddc ψ) :
    D.ddc (κ * (D.d ψ * D.dc ψ)) =
      -(κ₁ * (D.d ψ * D.dc ψ) * D.ddc ψ) - κ * (D.ddc ψ * D.ddc ψ) := by
  rw [ddc, D.dc_band hκ hc hxy hyy hθ, map_neg, D.d_mul, hd, hκ, D.d_mul, D.d_ddc,
    mul_zero, add_zero, neg_add, ← mul_assoc (κ₁ * D.d ψ), mul_assoc κ₁, sub_eq_add_neg]
  rfl

end Calculus

/-- Stokes for compactly supported forms on the punctured neighborhood.
The support condition is one-sided, so the potential may be unbounded. -/
structure Integration (D : Calculus A) where
  integral : A →+ ℝ
  compact : A → Prop
  mul_left (a : A) {b : A} : compact b → compact (a * b)
  derivative {b : A} : compact b → compact (D.d b)
  stokes {a : A} : compact a → integral (D.d a) = 0
  stokesC {a : A} : compact a → integral (D.dc a) = 0

namespace Integration

variable {D : Calculus A} (I : Integration D)

/-- The sign from the two applications of Stokes is positive. -/
theorem ibp {u β : A} (hu : D.parity u = u) (hβ : I.compact β) :
    I.integral (D.ddc u * β) = I.integral (u * D.ddc β) := by
  have h₁ := I.stokes (I.mul_left (D.dc u) hβ)
  have h₂ := I.stokesC (I.mul_left u (I.derivative hβ))
  rw [D.d_mul, D.dc_odd, hu, neg_mul, map_add, map_neg, ← sub_eq_add_neg] at h₁
  rw [D.dc_mul, hu, D.anti, mul_neg, map_add, map_neg, ← sub_eq_add_neg] at h₂
  exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂)

/-- Transfer ddᶜ to a cutoff with closed residual factor T. For (4.10)
take T = ddᶜu ∧ ω^(n−2), for (4.14) take T = ω^(n−2). -/
theorem transfer {u a T : A} (hu : D.parity u = u) (hs : I.compact (a * T))
    (hd : D.d T = 0) (hc : D.dc T = 0) :
    I.integral (D.ddc u * (a * T)) = I.integral (u * (D.ddc a * T)) := by
  rw [I.ibp hu hs, D.ddc_mul_closed hd hc]

end Integration
end DivisorNeighborhoods.Forms
