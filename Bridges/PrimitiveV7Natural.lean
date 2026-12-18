module

public import Bridges.PrimitiveV7Open

/-!
# Naturality of smoothness, the order and the curvature identity

Use the open-inclusion pullback on both sides of the equation. The
exterior derivative on the open manifold may be constructed using any
other countable adapted atlas.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Primitive
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open ANNS ManifoldExteriorDerivative Kahler Exterior
attribute [local instance] realStructure

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {θ : Section (E := E) (M := M) 2} {α : Section (E := E) (M := M) 1}

theorem ExactNear.chart [SigmaCompactSpace M] (h : ExactNear Y θ α) (hs : Smooth α)
    (y : M) (hy : y ∈ Y) :
    ∀ᶠ z in 𝓝 (chartAt E y y), coordinate (chartAt E y) θ z =
      (2 * Real.pi)⁻¹ • extDeriv (coordinate (chartAt E y) α) z := by
  obtain ⟨C⟩ := SmoothBundle.nonempty_adaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  obtain ⟨V,ho,hi,he⟩ := h
  let c := chartAt E y
  have hx := c.map_source (mem_chart_source E y)
  filter_upwards [c.open_target.eventually_mem hx,
    Coordinates.pull_eventually E y (ho.eventually_mem (hi hy))] with z hz hv
  rw [← hs.d_chart C y hz,coordinate,he C _ hv]
  rfl

end DivisorNeighborhoods.Primitive

namespace DivisorNeighborhoods.Lecture.Native
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS ManifoldExteriorDerivative Bundle Kahler Primitive Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000
attribute [local instance] Primitive.realStructure

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} {n : ℕ}
    (h : A.Pure n) (O : Opens X) {p : ℕ}

theorem restrict_smooth (α : letI := h.charted; Section (E := H n) (M := X) p) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    Smooth α → Smooth (restrictForm h O α) := by
  let := h.charted
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  intro hs x z hz
  apply Primitive.Regular.chart x hz
  let y := (g.coord x).symm z
  refine ⟨y,g.mem y,?_⟩
  apply ContDiffAt.congr_of_eventuallyEq _ (restrict_coordinate h O α y)
  rw [open_coord h y y]
  exact hs y.val _ ((h.coord y.val).map_source (h.mem _))

theorem restrict_divisible (α : letI := h.charted; Section (E := H n) (M := X) 1)
    {f : X → ℂ} {q : ℕ} (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    DivisibleAt f q α x.val → DivisibleAt (f ∘ Subtype.val) q (restrictForm h O α) x := by
  let := h.charted
  let g := Atlas.open_pure h O
  let := g.charted
  rintro ⟨β,hβ,hh⟩
  let c := h.coord x.val
  let d := g.coord x
  have he : d x = c x.val := open_coord h x x
  refine ⟨β,?_,(restrict_coordinate h O α x).trans ?_⟩
  · rwa [show chartAt (H n) x x = chartAt (H n) x.val x.val from he]
  have hf : ∀ᶠ z in 𝓝 (d x), coordinate c α z =
      f (c.symm z) ^ q • β z := by rw [he];exact hh
  filter_upwards [hf,inverse_germ h O x] with z hz hi
  change coordinate c α z = f (d.symm z).val ^ q • β z
  rw [hz,show (d.symm z).val = c.symm z from hi]

variable [SecondCountableTopology X]

theorem restrict_exact {Y : Set X}
    (θ : letI := h.charted; Section (E := H n) (M := X) 2)
    (α : letI := h.charted; Section (E := H n) (M := X) 1) :
    letI := h.charted
    letI := h.complex ∞
    letI := (Atlas.open_pure h O).charted
    letI := (Atlas.open_pure h O).complex ∞
    Smooth α → ExactNear Y θ α →
    ExactNear (Shrink.inside O Y) (restrictForm h O θ) (restrictForm h O α) := by
  let := h.charted
  let := h.complex ∞
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro hs he
  apply exact_of_charts (restrict_smooth h O α hs)
  intro y hy
  let c := h.coord y.val
  let d := g.coord y
  have hd : ∀ᶠ z in 𝓝 (d y), coordinate c θ z =
      (2 * Real.pi)⁻¹ • extDeriv (coordinate c α) z := by
    rw [show d y = c y.val from open_coord h y y]
    exact he.chart hs _ hy
  filter_upwards [restrict_coordinate h O θ y,hd,
    eventually_eventually_nhds.mpr (restrict_coordinate h O α y)] with z hz hez ht
  exact hz.trans (hez.trans (congrArg ((2 * Real.pi)⁻¹ • ·)
    (Filter.EventuallyEq.extDeriv_eq ht).symm))

end DivisorNeighborhoods.Lecture.Native
