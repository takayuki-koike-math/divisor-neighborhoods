module

public import Bridges.TraceDegreeIdentificationV7

/-!
# The surface intersection number in v7

On compact closed tests (2.8) identifies the divisor current with the
normalized curvature of the initial metric. In dimension two the curvature
itself is such a test. This gives the square integral in (2.9) with no
power of the Kähler form left over.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5600

local notation "Box" => ANNS.BoxFormStokes.Model

section Pairing

variable {n r : ℕ} {Z : Type} [TopologicalSpace Z] [ChartedSpace (H n) Z]
    [T2Space Z] [SigmaCompactSpace Z] [MeasurableSpace Z] {ν : Measure Z}
    [ChartedSpace (Box r) Z] [IsManifold 𝓘(ℝ,Box r) ∞ Z]
    {I : Type} {c : I → OpenPartialHomeomorph Z (Box r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) Z} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : Z → Z) ν k b)
    (TD t : m.B →+ ℝ) (a : m.B)
    (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (a * v) = t (m.D.ddc v))

include pl in
/-- The contribution of the logarithm in (2.8) vanishes on every
compactly supported closed form. -/
theorem pairing_closed_test (v : m.B) (hvc : IsCompact (m.rep.support v)) (hv : m.D.d v = 0) :
    TD v = m.rep.functional (a * v) := by
  have hdd : m.D.ddc v = 0 := by
    have h := m.D.anti v
    rw [hv,map_zero,eq_neg_iff_add_eq_zero,zero_add] at h
    exact h
  have h := pl v hvc
  rw [hdd,map_zero] at h
  exact sub_eq_zero.mp h

include pl in
/-- Equation (2.9) for a surface, with a = iΘ/(2π). -/
theorem surface_square (ha : m.D.d a = 0) (hka : IsCompact (m.rep.support a)) (hn : n = 2) :
    TD (a * m.Ω ^ (n-2)) / (n-2).factorial = ∫ x, m.coeff (a * a) x ∂ν := by
  rw [show n-2 = 0 by omega,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  exact (pairing_closed_test m TD t a pl a hka ha).trans
    (m.integral _ (m.rep.integration.mul_left a (b := a) hka))

end Pairing

attribute [local instance] OnOpen.complexCharts OnOpen.complexStructure

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    {k : Kahler.Background (H n) X}
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)
    {Ω : TopologicalSpace.Opens X} (hne : Nonempty Ω) [SigmaCompactSpace Ω]
    {Y : Set X} {ν : Measure Ω} {κ : Kahler.Form (H n) Ω}
    (m : Kahler.Model (OnOpen.oriented hne C) (id : Ω → Ω) ν κ.toBackground
      (LinearEquiv.refl ℂ (H n)))
    {J : Type} {U : J → Set X} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i)

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H n)) C continuous_id hk hd hv)

/-- On a surface the ambient degree for any metric equals the integral
of the wedge square of the compactly supported Chern form on Ω. -/
theorem qOmega_surface (hω : Tensor.Restriction k κ) (hY : IsCompact (Shrink.inside Ω Y))
    (g : Reference (OnOpen.restrictLine Ω L)) {K : Set Ω} (hK : IsCompact K)
    (hout : ∀ x ∉ K, g.curvature (OnOpen.restrictCover Ω cover) x = 0)
    (TD t : m.B →+ ℝ) (a : m.B)
    (he : ∀ x, m.ev x a = put (g.curvature (OnOpen.restrictCover Ω cover) x))
    (ha : m.D.d a = 0) (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (a * v) = t (m.D.ddc v))
    (T : (modelX).B →+ ℝ) (hp : DivisorPush N C hk hd hv hne m Y TD T)
    (h : Reference L) (hn : n = 2) :
    qOmega N C hk hd hv cover T h = ∫ x, m.coeff (a * a) x ∂ν := by
  have hka : IsCompact (m.rep.support a) :=
    m.compact_of_vanish hK a (fun x hx => by rw [he,hout x hx,map_zero])
  exact (qOmega_eq N C hk hd hv hne m cover hω hY g hK hout TD t a he ha pl T hp h).trans
    (surface_square m TD t a pl ha hka hn)

end DivisorNeighborhoods.Trace
