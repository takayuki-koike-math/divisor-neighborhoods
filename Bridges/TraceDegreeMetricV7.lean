module

public import Bridges.TraceDegreeClosedV7
public import Bridges.TraceEqualityV7

/-!
# Changing the metric in the divisor pairing of v7

Multiply the logarithmic ratio by a cutoff equal to one near Y.
Closedness of the divisor current and of the Kähler form kills this
compactly supported change without affecting the curvature germ.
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

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {I : Type} {U : I → Set X} {Y K : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (g : Reference L)

theorem ratio_near_support (hY : IsCompact Y) (h : Reference L) :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      ∀ x ∈ Y, ∀ᶠ y in 𝓝 x,
        h.curvature cover y = g.curvature cover y - levi (H n) f y := by
  obtain ⟨u,hu,he⟩ := metric_ratio cover g h
  obtain ⟨χ,hs,hc,_,hone,_⟩ := Primitive.cutoff_inside (E := H n) hY isOpen_univ (subset_univ Y)
  refine ⟨χ * u,hs.mul hu,HasCompactSupport.mul_right (f' := u)
    (show HasCompactSupport χ from hc),?_⟩
  intro x hx
  filter_upwards [(hone x hx).eventually_nhds] with y hy
  have hh : u =ᶠ[𝓝 y] χ * u := by
    filter_upwards [hy] with z hz
    rw [Pi.mul_apply,hz,one_mul]
  have hlev : levi (H n) u y = levi (H n) (χ * u) y :=
    Connection.ddc_congr (Coordinates.pull_eventually (H n) y hh)
  exact (he y).trans (congrArg (g.curvature cover y - ·) hlev)

variable [MeasurableSpace X] {ν : Measure X}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)

/-- A compact test agreeing with the curvature pairing for h near Y.
Its divisor integral is the one used in (2.9), for the metric g. -/
theorem degree_test (hY : IsCompact Y) (hK : IsCompact K)
    (hout : ∀ x ∉ K, g.curvature cover x = 0)
    (TD t : m.B →+ ℝ) (a : m.B) (he : ∀ x, m.ev x a = put (g.curvature cover x))
    (ha : m.D.d a = 0) (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (a * v) = t (m.D.ddc v)) (h : Reference L) :
    ∃ w : m.B, IsCompact (m.rep.support w) ∧
      (∀ x ∈ Y, ∀ᶠ y in 𝓝 x, m.ev y w =
        put (h.curvature cover y) * put (k.coeff y y) ^ (n-2)) ∧
      TD w = TD (a * m.Ω ^ (n-2)) := by
  obtain ⟨f,hf,hfc,hrat⟩ := ratio_near_support cover g hY h
  have hr : Regular (H n) (id : X → X) f := fun x => Coordinates.smooth_pull (hf x)
  let d := m.D.ddc (m.lift f)
  refine ⟨(a - d) * m.Ω ^ (n-2),?_,?_,?_⟩
  · have hcmp : IsCompact (m.rep.support (m.lift f)) := by
      apply m.compact_of_vanish hfc
      intro x hx
      rw [m.value hr,id_eq,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,
        put_scalar,map_zero]
    apply m.compact_of_vanish (hK.union hcmp)
    intro x hx
    have hs : m.rep.support d ⊆ m.rep.support (m.lift f) :=
      (m.rep.dsupp _).trans (m.rep.dcsupp _)
    have hdx : x ∉ m.rep.support d := fun hy => hx (Or.inr (hs hy))
    rw [m.supp] at hdx
    have hd : m.ev x d = 0 := of_not_not fun e => hdx (subset_closure e)
    have hz : m.ev x (a - d) = 0 := by
      rw [map_sub]
      apply sub_eq_zero.mpr
      rw [hd,he,hout x (fun h => hx (Or.inl h)),map_zero]
    rw [map_mul,hz,zero_mul]
  · intro x hx
    filter_upwards [hrat x hx] with y hy
    unfold d
    rw [map_mul,map_sub,he,m.ddc hr,id_eq,map_pow,m.kahler,id_eq,hy,map_sub]
  · have hz := divisor_ddc_zero m TD t a ha (fun x => ⟨_,he x⟩) pl f hf hfc
    rw [sub_mul,map_sub,show TD (d * m.Ω ^ (n-2)) = 0 from hz,sub_zero]

end DivisorNeighborhoods.Trace
