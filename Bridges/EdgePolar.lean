module

public import Bridges.EdgeGradient

/-!
# Testing the curvature in (4.5) on complex lines

The alternating operator norm on the real unit ball is detected by
v ↦ θ(v,Iv), with the very same bound. This uses both the reality and
the type of the form.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Complex Filter Set
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {θ : Piece E 2} {B : ℝ}

theorem Real11.line_sum (h : Real11 θ) (v w : E) :
    thetaEntry θ (v + I • w) =
      thetaEntry θ v + thetaEntry θ w - 2 * (θ ![v,w]).re := by
  have ha (x y t : E) : θ ![x,y + t] = θ ![x,y] + θ ![x,t] := by
    rw [flip θ (y + t) x,add_left,flip θ x y,flip θ x t]; ring
  have hn (x y : E) : θ ![x,-y] = -θ ![x,y] := by
    rw [flip θ (-y) x,neg_left,flip θ x y,neg_neg]
  rw [thetaEntry,smul_add,smul_smul,I_mul_I,neg_one_smul,add_left,ha,ha,hn,hn,
    h.invariant,flip θ v w,flip θ w (I • w)]
  simp only [Complex.add_re,Complex.neg_re,thetaEntry]
  ring

theorem Real11.line_diff (h : Real11 θ) (v w : E) :
    thetaEntry θ (v + I • -w) =
      thetaEntry θ v + thetaEntry θ w + 2 * (θ ![v,w]).re := by
  have hneg : thetaEntry θ (-w) = thetaEntry θ w := by
    rw [thetaEntry,smul_neg,neg_left,flip θ (-(I • w)) w,neg_left,flip θ w (I • w),
      thetaEntry,neg_neg,neg_neg]
  rw [h.line_sum,hneg,flip θ (-w) v,neg_left,flip θ v w,neg_neg,Complex.neg_re]
  ring

/-- The polarization estimate before restricting the two arguments to the
unit ball. -/
theorem Real11.mixed_estimate {Ω : Piece E 2} (h : Real11 θ) (ho : Real11 Ω)
    (hb : ∀ v, |thetaEntry θ v| ≤ B * thetaEntry Ω v) (v w : E) :
    ‖θ ![v,w]‖ ≤ B * ((thetaEntry Ω v + thetaEntry Ω w) / 2) := by
  have hr : ((θ ![v,w]).re : ℂ) = θ ![v,w] :=
    Complex.ext rfl (h.real v w).symm
  have h₁ := abs_le.mp (hb (v + I • w))
  have h₂ := abs_le.mp (hb (v + I • -w))
  rw [h.line_sum,ho.line_sum] at h₁
  rw [h.line_diff,ho.line_diff] at h₂
  rw [← hr,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

variable [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]

/-- Equivalence with the diagonal inequality on every complex line.
Both implications preserve B exactly. -/
theorem Real11.unit_iff (h : Real11 θ) (k : Background E M) (x : M) (hB : 0 ≤ B) :
    (∀ v : Fin 2 → E, (∀ i, (k.length x).size x (v i) ≤ 1) → ‖θ v‖ ≤ B) ↔
      ∀ v, |thetaEntry θ v| ≤ B * thetaEntry (k.coeff x x) v := by
  constructor
  · intro ht v
    by_cases hv : v = 0
    · subst v
      have hz (a : Piece E 2) : thetaEntry a 0 = 0 := by
        simpa using line_real_smul a 0 (0 : E)
      rw [hz,hz,abs_zero,mul_zero]
    let t := thetaEntry (k.coeff x x) v
    have hp : 0 < t := (k.pos x).pos v hv
    let r := (Real.sqrt t)⁻¹
    have hs : r ^ 2 = t⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt hp.le]
    have hu : (k.length x).size x (r • v) ≤ 1 := by
      change Real.sqrt (thetaEntry (k.coeff x x) (r • v)) ≤ 1
      rw [Real.sqrt_le_one,line_real_smul,hs]
      exact (inv_mul_cancel₀ hp.ne').le
    have hd := unit_curvature ht hu
    rw [line_real_smul,hs,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm] at hd
    exact hd
  · intro hd v hv
    have hnorm (i) : thetaEntry (k.coeff x x) (v i) ≤ 1 := Real.sqrt_le_one.mp (hv i)
    have he : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [he]
    refine (h.mixed_estimate (k.pos x).toReal11 hd _ _).trans ?_
    exact mul_le_of_le_one_right hB (by linarith [hnorm 0,hnorm 1])

end DivisorNeighborhoods.Kahler
