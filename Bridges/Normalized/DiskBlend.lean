module

public import Bridges.Normalized.FamilyApplication

/-!
# Smooth transverse coordinates for the closed tubes in §3

Interpolate between the original transverse coordinate on the lower
part of the strip and the polynomial on the upper part. The multiplier
that remains on crossing the seam has modulus one throughout the annulus.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open scoped ContDiff
set_option maxHeartbeats 1400000

def χ (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1/2)

def scale (a s : ℂ) : ℝ := 1 + (‖s‖ - 1) * χ a.im

def coeff (a s : ℂ) : ℂ := (χ a.im : ℂ) / s

def normal (a s w : ℂ) : ℂ := (scale a s : ℂ) * (w + coeff a s * w ^ 2)

private theorem annulus_ne (s : annulus) : (s : ℂ) ≠ 0 := by
  have hs : (3 : ℝ)/4 < ‖(s : ℂ)‖ := s.property.1
  exact norm_pos_iff.mp (by linarith)

theorem scale_bound (a : ℂ) (s : annulus) : 1/2 ≤ scale a s := by
  have hs : (3 : ℝ)/4 < ‖(s : ℂ)‖ := s.property.1
  have h₀ : 0 ≤ χ a.im := Real.smoothTransition.nonneg _
  have h₁ : χ a.im ≤ 1 := Real.smoothTransition.le_one _
  unfold scale
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) h₀]

theorem coeff_bound (a : ℂ) (s : annulus) : ‖coeff a s‖ ≤ 2 := by
  have hs : (3 : ℝ)/4 < ‖(s : ℂ)‖ := s.property.1
  have h₀ : 0 ≤ χ a.im := Real.smoothTransition.nonneg _
  have h₁ : χ a.im ≤ 1 := Real.smoothTransition.le_one _
  rw [coeff,norm_div,Complex.norm_real,Real.norm_of_nonneg h₀,
    div_le_iff₀ (norm_pos_iff.mpr (annulus_ne s))]
  linarith

private theorem transition_smooth (p : ℂ × ℂ) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => χ q.1.im) p := by
  have hi : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.1.im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => 2 * q.1.im - 1/2) p :=
    (contDiffAt_const.mul hi).sub contDiffAt_const
  exact Real.smoothTransition.contDiffAt.comp p ht

theorem scale_smooth (a : ℂ) (s : annulus) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => scale p.1 p.2) (a,(s : ℂ)) := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.2‖) (a,(s : ℂ)) :=
    contDiffAt_snd.norm ℝ (annulus_ne s)
  exact contDiffAt_const.add ((hn.sub contDiffAt_const).mul (transition_smooth _))

theorem coeff_smooth (a : ℂ) (s : annulus) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => coeff p.1 p.2) (a,(s : ℂ)) := by
  have ht : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (χ p.1.im : ℂ)) (a,(s : ℂ)) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (transition_smooth _)
  simp only [coeff,div_eq_mul_inv]
  exact ht.mul (contDiffAt_snd.inv (annulus_ne s))

theorem lower {a : ℂ} (ha : a.im ≤ 1/4) (s : annulus) (w : ℂ) :
    normal a s w = w := by
  have hl : χ a.im = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [normal,scale,coeff,hl]

theorem upper {a : ℂ} (ha : 3/4 ≤ a.im) (s : annulus) (w : ℂ) :
    normal a s w = (‖(s : ℂ)‖ : ℂ) / (s : ℂ) * poly s w := by
  have hu : χ a.im = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hs : scale a s = ‖(s : ℂ)‖ := by rw [scale,hu]; ring
  have h0 := annulus_ne s
  rw [normal,hs,coeff,hu,Complex.ofReal_one,poly]
  field_simp

private theorem seam {a b : ℂ} (s : annulus) (v : ℂ)
    (ha : a ∈ (MarkedFiber.model 1).strip) (hb : b ∈ (MarkedFiber.model 1).strip)
    (he : b.im = a.im + 1) :
    ‖normal a s ((s : ℂ) * v + v ^ 2)‖ = ‖normal b s v‖ := by
  have h₁ : -(1 : ℝ)/4 < a.im := by
    simpa [MarkedFiber.periods] using ha.1
  have h₂ : b.im < 5/4 := by
    simpa [MarkedFiber.periods] using hb.2
  rw [lower (by linarith : a.im ≤ 1/4),upper (by linarith : 3/4 ≤ b.im),
    norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (annulus_ne s)),one_mul,poly]

theorem norm_cross {a b u v : ℂ} {s : annulus}
    (ha : a ∈ (MarkedFiber.model 1).strip) (hb : b ∈ (MarkedFiber.model 1).strip)
    (h : Crossing a b u v (s : ℂ)) :
    ‖normal a s u‖ = ‖normal b s v‖ := by
  rcases h with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · simp only [normal,scale,coeff,e]
  · exact seam s v ha hb e
  · exact (seam s u hb ha e).symm

end DivisorNeighborhoods.Gamma.Family.Tubes
