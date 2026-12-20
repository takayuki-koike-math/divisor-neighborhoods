module

public import Bridges.Normalized.DiskRoot
public import Bridges.Normalized.DiskBlend

/-!
# A uniform inverse for the tube coordinates of §3

The same closed disc in the new coordinate works over the whole annulus.
Both changes of coordinates are smooth jointly in the strip variable,
the parameter and the transverse variable, including at the boundary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open scoped ContDiff

def decode (a s v : ℂ) := root (coeff a s) (v / (scale a s : ℂ))

private theorem scale_pos (a : ℂ) (s : annulus) : 0 < scale a s :=
  lt_of_lt_of_le (by norm_num) (scale_bound a s)

private theorem scale_ne (a : ℂ) (s : annulus) : (scale a s : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (scale_pos a s).ne'

theorem input_small (a : ℂ) (s : annulus) {v : ℂ} (hv : ‖v‖ ≤ 1/32) :
    ‖v / (scale a s : ℂ)‖ ≤ 1/16 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (scale_pos a s).le,
    div_le_iff₀ (scale_pos a s)]
  linarith [scale_bound a s]

theorem decode_mem (a : ℂ) (s : annulus) {v : ℂ} (hv : ‖v‖ ≤ 1/32) :
    decode a s v ∈ disc :=
  root_mem (coeff_bound a s) (input_small a s hv)

theorem decode_right (a : ℂ) (s : annulus) {v : ℂ} (hv : ‖v‖ ≤ 1/32) :
    normal a s (decode a s v) = v := by
  rw [normal,decode,root_right (coeff_bound a s) (input_small a s hv)]
  exact mul_div_cancel₀ v (scale_ne a s)

theorem normal_inj (a : ℂ) (s : annulus) : Set.InjOn (normal a s) disc := by
  intro x hx y hy he
  exact quad_inj (coeff_bound a s) hx hy (mul_left_cancel₀ (scale_ne a s) he)

private theorem joint_scale (a : ℂ) (s : annulus) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => (scale p.1.1 p.1.2 : ℂ)) ((a,(s : ℂ)),v) :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((scale_smooth a s).comp ((a,(s : ℂ)),v) (f := Prod.fst) contDiffAt_fst)

theorem normal_smooth (a : ℂ) (s : annulus) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => normal p.1.1 p.1.2 p.2) ((a,(s : ℂ)),w) :=
  (joint_scale a s w).mul (contDiffAt_snd.add
    (((coeff_smooth a s).comp ((a,(s : ℂ)),w) (f := Prod.fst) contDiffAt_fst).mul
      (contDiffAt_snd.pow 2)))

theorem decode_smooth (a : ℂ) (s : annulus) {v : ℂ} (hv : ‖v‖ ≤ 1/32) :
    ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => decode p.1.1 p.1.2 p.2) ((a,(s : ℂ)),v) := by
  have hd : ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => p.2 / (scale p.1.1 p.1.2 : ℂ))
      ((a,(s : ℂ)),v) := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_snd.mul ((joint_scale a s v).inv (scale_ne a s))
  have hc : ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => coeff p.1.1 p.1.2) ((a,(s : ℂ)),v) :=
    (coeff_smooth a s).comp ((a,(s : ℂ)),v) (f := Prod.fst) contDiffAt_fst
  exact (root_smooth (coeff_bound a s) (input_small a s hv)).comp ((a,(s : ℂ)),v)
    (f := fun p : (ℂ × ℂ) × ℂ => (coeff p.1.1 p.1.2,p.2 / (scale p.1.1 p.1.2 : ℂ)))
    (hc.prodMk hd)

end DivisorNeighborhoods.Gamma.Family.Tubes
