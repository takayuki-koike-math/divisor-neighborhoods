module

public import Bridges.TraceSurfaceSquareV7

/-!
# Pairing with a second compactly supported curvature on Ω

Use (2.8) on this closed test, then change the first factor by a
globally exact form. Compactness is only needed for the test.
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
theorem pairing_second_metric [IsManifold 𝓘(ℂ,H n) ∞ Z]
    {J : Type} {U : J → Set Z} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : Z, ∃ i, x ∈ U i) (g h : Reference L)
    (he : ∀ x, m.ev x a = put (g.curvature cover x))
    (ha : m.D.d a = 0) {K : Set Z} (hK : IsCompact K)
    (hout : ∀ x ∉ K, h.curvature cover x = 0) :
    ∃ v : m.B, (∀ x, m.ev x v = put (h.curvature cover x)) ∧
      IsCompact (m.rep.support v) ∧ TD v = ∫ x, m.coeff (v * v) x ∂ν := by
  obtain ⟨u,hu,hd⟩ := metric_ratio cover g h
  have hr : Regular (H n) (id : Z → Z) u := fun x => Coordinates.smooth_pull (hu x)
  let p := m.D.dc (m.lift u)
  let v := a - m.D.d p
  have hval (x : Z) : m.ev x v = put (h.curvature cover x) := by
    change m.ev x (a - m.D.ddc (m.lift u)) = _
    rw [map_sub,he,m.ddc hr,id_eq,hd,map_sub]
  have hv : IsCompact (m.rep.support v) :=
    m.compact_of_vanish hK v fun x hx => by rw [hval,hout x hx,map_zero]
  have hvd : m.D.d v = 0 := by
    rw [show v = a - m.D.d p from rfl,map_sub,ha,m.D.d_sq,sub_zero]
  refine ⟨v,hval,hv,?_⟩
  have hz := m.rep.integration.stokes (m.rep.integration.mul_left p (b := v) hv)
  rw [m.D.d_mul,hvd,mul_zero,add_zero] at hz
  change m.rep.functional (m.D.d p * v) = 0 at hz
  refine Eq.trans ?_ (m.integral (v * v) (m.rep.integration.mul_left v (b := v) hv))
  rw [pairing_closed_test m TD t a pl v hv hvd,
    show v * v = a * v - m.D.d p * v from sub_mul _ _ _,map_sub,hz,sub_zero]

end Pairing

end DivisorNeighborhoods.Trace
