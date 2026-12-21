module

public import Bridges.Normalized.CylinderMaximum

/-!
# Comparison with an affine function on a finite cylinder

Subtract the harmonic function of the height with the prescribed slope,
then apply the same periodic maximum principle as in Koike–Ogawa §5.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.OneVariable _root_.Metric Real Filter Set InnerProductSpace
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- The two boundary bounds may differ. The coefficient of either bound
is proportional to the distance to the opposite end. -/
theorem affine_cylinder_bound {f : ℂ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ b}) (hp : Function.Periodic f 1)
    (hs : SubharmonicOn (Disc.finite f) {z : ℂ | 0 < z.im ∧ z.im < b})
    {A B : ℝ} (ha : ∀ z : ℂ, z.im = 0 → f z ≤ A) (ht : ∀ z : ℂ, z.im = b → f z ≤ B)
    {z : ℂ} (hz : 0 ≤ z.im ∧ z.im ≤ b) :
    b * f z ≤ (b - z.im) * A + z.im * B := by
  let D := {p : ℂ | 0 < p.im ∧ p.im < b}
  let L := ((B - A) / b) • Complex.im
  have op : IsOpen D := isOpen_Ioo.preimage Complex.continuous_im
  have cf : ContinuousOn f D := hc.mono fun _ h => ⟨h.1.le,h.2.le⟩
  have cl : Continuous L := by unfold L; fun_prop
  have cp := hc.sub cl.continuousOn
  have pp : Function.Periodic (f - L) 1 := by
    intro p
    simp [L,hp p]
  have sp : SubharmonicOn (Disc.finite (f - L)) D := by
    apply (Disc.finite_iff op (cf.sub cl.continuousOn)).mpr
    intro p h
    filter_upwards [small_discs (op.mem_nhds h)] with r hr
    have hf : CircleIntegrable f p r := by
      apply ContinuousOn.circleIntegrable'
      rw [abs_of_pos hr.1]
      exact cf.mono (sphere_subset_closedBall.trans hr.2)
    have hl : CircleIntegrable L p r := cl.continuousOn.circleIntegrable'
    have hm : HarmonicOnNhd L (closedBall p |r|) :=
      fun _ _ => analyticAt_id.harmonicAt_im.const_smul
    rw [circleAverage_sub hf hl,hm.circleAverage_eq]
    exact sub_le_sub (Disc.mean cf hs hr) le_rfl
  have he (p : ℂ) (h : p.im = 0) : (f - L) p ≤ A := by
    simpa [L,h] using ha p h
  have he' (p : ℂ) (h : p.im = b) : (f - L) p ≤ A := by
    change f p - ((B - A) / b) * p.im ≤ A
    rw [h,div_mul_cancel₀ _ hb.ne']
    linarith [ht p h]
  have h := cylinder_bound hb cp pp sp he he' hz
  change f z - ((B - A) / b) * z.im ≤ A at h
  field_simp at h
  linarith

/-- Extend one end of the cylinder arbitrarily far while retaining a
uniform bound there. Its contribution to a fixed level tends to zero. -/
theorem affine_forward {t M B : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, 0 < k → ((n : ℝ) + k) * t ≤ (n : ℝ) * B + (k : ℝ) * M) :
    t ≤ M := by
  by_contra! hgt
  obtain ⟨k,hk⟩ := exists_nat_gt (((n : ℝ) * (B - t)) / (t - M))
  have hlt : ((n : ℝ) * (B - t)) / (t - M) < (k + 1 : ℕ) :=
    hk.trans (by simp)
  have hs := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hlt
  linarith [h (k+1) k.succ_pos]

end DivisorNeighborhoods.Gamma.Family.Tubes
