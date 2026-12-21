module

public import Bridges.Normalized.JointQuadratic

/-!
# The transverse germ and the marked period in §3

Choose the representative on the whole common disc. The inverse is analytic
on its image by the nonvanishing derivative at every point of that disc.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open ANNS.ChapterIV.Suspension

theorem fiber_open (s : annulus) : IsOpenMap (fun w : ↥disc => poly s w.val) := by
  intro U hU
  have h : (fun w : ↥disc => poly s w.val) '' U =
      (fun w : ℂ => (s, w)) ⁻¹'
        ((fun p : annulus × ↥disc => (p.1, poly p.1 p.2.val)) '' (Prod.snd ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(s, w), hw, rfl⟩
    · rintro ⟨⟨t, w⟩, hw, he⟩
      change (t, poly t w.val) = (s, y) at he
      cases he
      exact ⟨w, hw, rfl⟩
  rw [h]
  exact (joint_open _ (hU.preimage continuous_snd)).preimage (by fun_prop)

def transverse (s : annulus) : OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict ((inj s).toPartialEquiv (poly s) disc)
    (show ContinuousOn (poly s) disc by unfold poly; fun_prop) (fiber_open s)
    (show IsOpen disc from Metric.isOpen_ball)

theorem transverse_analytic (s : annulus) (w : ℂ) : AnalyticAt ℂ (transverse s) w := by
  change AnalyticAt ℂ (poly s) w
  unfold poly
  fun_prop

def germ (s : annulus) : Germ where
  e := transverse s
  zero := Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)
  fixed := by change poly s 0 = 0; simp [poly]
  regular := fun w _ => transverse_analytic s w
  inverse := by
    intro y hy
    have ha := transverse_analytic s ((transverse s).symm y)
    have hn : deriv (transverse s) ((transverse s).symm y) ≠ 0 :=
      regular s _ ((transverse s).map_target hy)
    exact (transverse s).analyticAt_symm hy ha
      (ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hn).hasFDerivAt.fderiv
  nonzero := regular s 0 (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))

/-- The marked square elliptic curve with transverse return map `λw + w²`. -/
def data (s : annulus) : Data := ⟨Complex.I, by simp, germ s⟩

theorem tau (s : annulus) : (data s).τ = Complex.I := rfl

theorem fiber (s : annulus) : ((data s).f : ℂ → ℂ) = poly s := rfl

theorem source (s : annulus) : (data s).f.source = disc := rfl

theorem multiplier (s : annulus) : deriv (data s).f 0 = (s : ℂ) := by
  rw [fiber, deriv_poly, zero_add, add_zero]

end DivisorNeighborhoods.Gamma.Family
