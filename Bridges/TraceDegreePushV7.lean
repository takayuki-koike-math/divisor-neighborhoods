module

public import Bridges.TraceDegreeSupportV7

/-!
# Evaluating the divisor current on ambient forms

In the definition of q in v7 the test form lives on X. Its restriction
to Ω agrees near the compact support Y with a compact test form on Ω.
The local Poincaré–Lelong formula makes the resulting value independent
of this choice.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {n r : ℕ} {Z : Type} [TopologicalSpace Z] [ChartedSpace (H n) Z]
    [T2Space Z] [SigmaCompactSpace Z] [IsManifold 𝓘(ℂ,H n) ∞ Z]
    {I : Type} {U : I → Set Z} {Y : Set Z}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : Z, ∃ i, x ∈ U i) (e : Equations Y L)
    [MeasurableSpace Z] {ν : Measure Z}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) Z]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Z]
    {J : Type} {c : J → OpenPartialHomeomorph Z (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) Z} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : Z → Z) ν k b)
    (TD : m.B →+ ℝ) (pl : LocalPL m TD e)
    (hY : IsCompact Y) {A : Type} [AddCommGroup A]
    (read : Z → A →+ Exterior.Total (H n))
    (res : ∀ v : A, ∃ w : m.B, ∀ z, m.ev z w = read z v)

include hY res in
private theorem divisor_tests :
    ∃ u : A →+ m.B, ∀ v, IsCompact (m.rep.support (u v)) ∧
      ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, m.ev y (u v) = read y v := by
  choose w hw using res
  obtain ⟨χ,hχ,hk,_,h₁,_⟩ := Primitive.cutoff_inside (E := H n) hY isOpen_univ (subset_univ Y)
  have hr : Regular (H n) (id : Z → Z) χ := fun x => Coordinates.smooth_pull (hχ x)
  let u : A →+ m.B := {
    toFun := fun v => m.lift χ * w v
    map_zero' := by
      have h : w 0 = 0 := m.faithful fun z => by rw [hw,map_zero,map_zero]
      rw [h,mul_zero]
    map_add' := fun v t => by
      have h : w (v + t) = w v + w t := m.faithful fun z => by rw [map_add,hw,hw,hw,map_add]
      rw [h,mul_add] }
  refine ⟨u,fun v => ⟨m.compact_of_vanish hk _ ?_,?_⟩⟩
  · intro z hz
    have he : χ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    change m.ev z (m.lift χ * w v) = 0
    rw [map_mul,m.value hr,id_eq,he,put_scalar,Complex.ofReal_zero,map_zero,zero_mul]
  · intro x hx
    filter_upwards [h₁ x hx] with y hy
    change m.ev y (m.lift χ * w v) = _
    rw [map_mul,m.value hr,id_eq,hy,put_scalar,Complex.ofReal_one,map_one,hw]
    exact _root_.one_mul (read y v)

include hY res in
/-- A compactly supported representative of a restricted ambient form near Y. -/
theorem divisor_test (v : A) :
    ∃ w : m.B, IsCompact (m.rep.support w) ∧
      ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, m.ev y w = read y v := by
  obtain ⟨u,hu⟩ := divisor_tests m hY read res
  exact ⟨u v,hu v⟩

include cover pl hY res in
/-- Push the divisor current to the ambient forms. Every compact test
agreeing with the ambient form near Y computes the same value. -/
theorem push_divisor :
    ∃ T : A →+ ℝ, ∀ (v : A) (w : m.B), IsCompact (m.rep.support w) →
      (∀ x ∈ Y, ∀ᶠ y in 𝓝 x, m.ev y w = read y v) → T v = TD w := by
  obtain ⟨u,hu⟩ := divisor_tests m hY read res
  refine ⟨TD.comp u,?_⟩
  intro v w hw he
  have hk : IsCompact (m.rep.support (u v - w)) := by
    apply m.compact_of_vanish ((hu v).1.union hw)
    intro z hz
    have h₀ (a : m.B) (ha : z ∉ m.rep.support a) : m.ev z a = 0 := by
      rw [m.supp] at ha
      exact of_not_not fun h => ha (subset_closure h)
    rw [map_sub,h₀ _ (fun h => hz (.inl h)),h₀ _ (fun h => hz (.inr h)),sub_self]
  change TD (u v) = TD w
  rw [← sub_eq_zero,← map_sub]
  apply divisor_vanish cover e m TD pl _ hk
  intro x hx
  filter_upwards [(hu v).2 x hx,he x hx] with y hy hy'
  rw [map_sub,hy,hy',sub_self]

include hY in
/-- Localize the primitive, keeping its exterior derivative unchanged
near the support of the divisor. -/
theorem localize_derivative (w : m.B) :
    ∃ z : m.B, IsCompact (m.rep.support z) ∧
      ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, m.ev y (m.D.d z) = m.ev y (m.D.d w) := by
  obtain ⟨z,hz,he⟩ := divisor_test m hY (fun x => (m.ev x).toAddMonoidHom)
    (fun v => ⟨v,fun _ => rfl⟩) w
  refine ⟨z,hz,?_⟩
  intro x hx
  have hs : x ∉ m.rep.support (z - w) := by
    rw [m.supp]
    change x ∉ tsupport (fun y => m.ev y (z - w))
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [he x hx] with y hy
    change m.ev y z = m.ev y w at hy
    rw [map_sub,hy,sub_self]
    rfl
  have hd : x ∉ m.rep.support (m.D.d (z - w)) := mt (@m.rep.dsupp (z - w) x) hs
  rw [m.supp] at hd
  change x ∉ tsupport (fun y => m.ev y (m.D.d (z - w))) at hd
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hd] with y hy
  change m.ev y (m.D.d (z - w)) = 0 at hy
  rwa [map_sub,map_sub,sub_eq_zero] at hy

end DivisorNeighborhoods.Trace
