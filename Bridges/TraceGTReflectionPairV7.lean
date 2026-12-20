module

public import Bridges.TraceGTMirrorV7
public import Bridges.TraceGTZeroTestV7

/-!
# Weak differentiation of the reflection series

For a single reflection, the inverse dilation fixes the face. Its
pullback of a test therefore differs from the test by a function
vanishing on the face. This comparison identifies the boundary terms
without introducing a trace of the original weak derivative. Summing
the resulting identities uses just the moment at the current order.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i j : Fin (r+1)} {b a : ℕ → ℝ} {m : ℕ}
    {f d F D φ : Box r → ℝ}
local notation "U" => side i
local notation "e" => Pi.basisFun ℝ (Fin (r+1))

/-- Pairing characterization of the extension of an order-m normal
derivative, with the positive side kept unchanged. -/
def Extends (i : Fin (r+1)) (b a : ℕ → ℝ) (m : ℕ) (f F : Box r → ℝ) : Prop :=
  ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    HasSum (fun k => (a k * (-b k)^m) * (∫ z, reflected i (b k) f z * φ z))
      ((∫ z, F z * φ z) - (∫ z in side i, f z * φ z))

private theorem smooth_test_deriv (j : Fin (r+1)) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (partialR j φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem face_difference {ψ : Box r → ℝ}
    (hf : MemLp f 2 volume) (hd : MemLp d 2 volume)
    (he : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ {z | 0 < z i} →
      HasCompactSupport ψ → (∫ z, f z * partialR j ψ z) = -(∫ z, d z * ψ z))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hc' : HasCompactSupport ψ)
    (heq : ∀ z : Box r, z i = 0 → ψ z = φ z) :
    (∫ z in U, f z * partialR j ψ z) + (∫ z in U, d z * ψ z) =
      (∫ z in U, f z * partialR j φ z) + (∫ z in U, d z * φ z) := by
  have h := face_test hf hd he (hψ.sub hφ) (hc'.sub hc)
    (fun _ z hz => sub_eq_zero.mpr (heq z hz))
  have hs (z) : partialR j (ψ-φ) z = partialR j ψ z - partialR j φ z := by
    rw [partialR,fderiv_sub (hψ.differentiable (by simp) z) (hφ.differentiable (by simp) z)]
    rfl
  have hi {w : Box r → ℝ} (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w) :
      Integrable (fun z => f z * partialR j w z) (volume.restrict U) ∧
      Integrable (fun z => d z * w z) (volume.restrict U) :=
    ⟨(hf.integrable_mul (show MemLp (partialR j w) 2 volume from
      (smooth_test_deriv j hw).continuous.memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ (e j)))).restrict,
      (hd.integrable_mul (show MemLp w 2 volume from hw.continuous.memLp_of_hasCompactSupport hk)).restrict⟩
  change (∫ z in U, f z * partialR j (ψ-φ) z) = -(∫ z in U, d z * (ψ-φ) z) at h
  simp only [hs,Pi.sub_apply,mul_sub] at h
  rw [integral_sub (hi hψ hc').1 (hi hφ hc).1,integral_sub (hi hψ hc').2 (hi hφ hc).2] at h
  linarith

private theorem single_reflection {t : ℝ} (ht : 0 < t)
    (hf : MemLp f 2 volume) (hd : MemLp d 2 volume)
    (he : ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ {z | 0 < z i} →
      HasCompactSupport ψ → (∫ z, f z * partialR j ψ z) = -(∫ z, d z * ψ z))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, reflected i t f z * partialR j φ z) +
      (if j = i then -t else 1) * (∫ z, reflected i t d z * φ z) =
      -((∫ z in U, f z * partialR j φ z) + (∫ z in U, d z * φ z)) := by
  have hψ := hφ.comp (mirror i t⁻¹).contDiff
  have hc' := mirror_compact i ht hc
  rw [reflected_pair ht hf (smooth_test_deriv j hφ) (hc.fderiv_apply ℝ (e j)),
    reflected_pair ht hd hφ hc]
  have hmove : (∫ z in U, f z * partialR j (φ ∘ mirror i t⁻¹) z) =
      (if j = i then -t⁻¹ else 1) * ∫ z in U, f z * partialR j φ (mirror i t⁻¹ z) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [mirror_partial i j t hφ,mul_left_comm]
  by_cases hj : j = i
  · have h := face_difference hf hd he hφ hc hψ hc'
      (fun z hz => congrArg φ (mirror_face t hz))
    rw [← h,hmove,ite_eq_left hj,ite_eq_left hj]
    simp only [Function.comp_apply]
    rw [← mul_assoc,neg_mul,mul_inv_cancel₀ ht.ne']
    ring
  · have h := face_test hf hd he hφ hc (fun h => (hj h).elim)
    have h' := face_test hf hd he hψ hc' (fun h => (hj h).elim)
    change (∫ z in U, f z * partialR j φ z) = -(∫ z in U, d z * φ z) at h
    change (∫ z in U, f z * partialR j (φ ∘ mirror i t⁻¹) z) =
      -(∫ z in U, d z * φ (mirror i t⁻¹ z)) at h'
    rw [hmove,ite_eq_right hj,one_mul] at h'
    rw [ite_eq_right hj,h,h']
    ring

/-- A tangential derivative preserves the reflection weights. A normal
derivative increases the matching order by one. -/
theorem extends_derivative (hb : ∀ k, 1 ≤ b k)
    (ha : ∀ m : ℕ, HasSum (fun k => a k * (-b k)^m) 1)
    (hf : MemLp f 2 volume) (hd : MemLp d 2 volume)
    (he : ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ {z | 0 < z i} →
      HasCompactSupport φ → (∫ z, f z * partialR j φ z) = -(∫ z, d z * φ z))
    (hF : Extends i b a m f F) (hD : Extends i b a (if j = i then m+1 else m) d D)
    (φ : Box r → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, F z * partialR j φ z) = -(∫ z, D z * φ z) := by
  have hs := (hF _ (smooth_test_deriv j hφ) (hc.fderiv_apply ℝ (e j))).add (hD φ hφ hc)
  let q := -((∫ z in U, f z * partialR j φ z) + (∫ z in U, d z * φ z))
  have hq := (ha m).mul_right q
  rw [one_mul] at hq
  have heq : (fun k => (a k * (-b k)^m) * q) =
      (fun k => (a k * (-b k)^m) * (∫ z, reflected i (b k) f z * partialR j φ z) +
        (a k * (-b k)^(if j = i then m+1 else m)) * (∫ z, reflected i (b k) d z * φ z)) := by
    funext k
    unfold q
    rw [← single_reflection (zero_lt_one.trans_le (hb k)) hf hd he hφ hc]
    split <;> ring
  rw [heq] at hq
  have h := hs.unique hq
  unfold q at h
  linarith

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
