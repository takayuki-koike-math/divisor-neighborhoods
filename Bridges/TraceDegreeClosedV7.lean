module

public import Bridges.TraceStokesV7

/-!
# Closedness of the divisor current in Section 2

Test (2.8) on exact forms. Stokes applies to the compactly supported
primitive multiplied by the closed curvature two-form. This also gives
the vanishing on compactly supported changes of the metric.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X] {ν : Measure X}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)

private theorem two_central {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (z : Piece E 2) (w : Total E) :
    put z * w = w * put z := by
  let : Ring (Total E) := inferInstance
  induction w using total_induction with
  | h₀ => rw [mul_zero,zero_mul]
  | h₁ y => exact (two_commute z y).eq
  | h₂ _ _ ha hb => rw [mul_add,add_mul,ha,hb]

variable (TD t : m.B →+ ℝ) (a : m.B) (ha : m.D.d a = 0)
    (ha₂ : ∀ x, ∃ z : Piece (H n) 2, m.ev x a = put z)
    (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (a * v) = t (m.D.ddc v))

include ha ha₂ pl in
/-- The divisor current is closed by (2.8) and compact Stokes. -/
theorem divisor_closed (v : m.B) (hv : IsCompact (m.rep.support v)) :
    TD (m.D.d v) = 0 := by
  have hc (w : m.B) : a * w = w * a := by
    apply m.faithful
    intro x
    obtain ⟨z,hz⟩ := ha₂ x
    rw [map_mul,map_mul,hz]
    exact two_central z (m.ev x w)
  have hs : IsCompact (m.rep.support (v * a)) := by
    rw [← hc v]
    exact m.rep.integration.mul_left a (b := v) hv
  have h := m.rep.integration.stokes hs
  rw [m.D.d_mul,ha,mul_zero,add_zero,← hc] at h
  change m.rep.functional (a * m.D.d v) = 0 at h
  have e := pl (m.D.d v) (hv.of_isClosed_subset (m.rep.closed _) (m.rep.dsupp _))
  rw [h,sub_zero,Forms.Calculus.ddc,m.D.anti,map_neg,m.D.d_sq,neg_zero,map_zero] at e
  exact e

include ha ha₂ pl in
/-- The change of metric pairs trivially with the current. The primitive
is dᶜf ∧ ω^(n−2), supported in the support of f. -/
theorem divisor_ddc_zero (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (hfc : HasCompactSupport f) : TD (m.D.ddc (m.lift f) * m.Ω ^ (n-2)) = 0 := by
  have hr : Regular (H n) (id : X → X) f := fun x => Coordinates.smooth_pull (hf x)
  have hs : IsCompact (m.rep.support (m.lift f)) := by
    apply m.compact_of_vanish hfc
    intro x hx
    rw [m.value hr,id_eq,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,
      put_scalar,map_zero]
  have hdc := hs.of_isClosed_subset (m.rep.closed _) (m.rep.dcsupp _)
  let v := m.D.dc (m.lift f) * m.Ω ^ (n-2)
  have hv : IsCompact (m.rep.support v) := by
    apply m.compact_of_vanish hdc
    intro x hx
    rw [m.supp] at hx
    have hz : m.ev x (m.D.dc (m.lift f)) = 0 := of_not_not fun h => hx (subset_closure h)
    unfold v
    rw [map_mul,hz,zero_mul]
  have h := divisor_closed m TD t a ha ha₂ pl v hv
  unfold v at h
  rw [m.D.d_mul,m.d_omega_power,mul_zero,add_zero] at h
  exact h

end DivisorNeighborhoods.Trace
