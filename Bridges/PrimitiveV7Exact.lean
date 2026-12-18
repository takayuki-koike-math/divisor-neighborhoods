module

public import Bridges.PrimitiveV7Curvature

/-!
# Intrinsic exactness for the real exterior derivative of ANNS

The neighborhood where the equality holds is chosen before the countable
collection of bundle charts used for computing the exterior derivative.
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


open ANNS ManifoldExteriorDerivative ManifoldSimplexCurrents Kahler Exterior

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

attribute [local instance] realStructure

variable {p : ℕ} {η : Section (E := E) (M := M) p}

theorem equal_at {β : Section (E := E) (M := M) p} {x y : M}
    (hy : x ∈ (chartAt E y).source)
    (he : coordinate (chartAt E y) η (chartAt E y x) =
      coordinate (chartAt E y) β (chartAt E y x)) :
    η x = β x := by
  let c := chartAt E x
  let d := chartAt E y
  have hx : x ∈ c.source := mem_chart_source E x
  have ht : c x ∈ (c.symm.trans d).source :=
    ⟨c.map_source hx,show c.symm (c x) ∈ d.source by rwa [c.left_inv hx]⟩
  have hv : c.symm.trans d (c x) = d x := congrArg d (c.left_inv hx)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) x
  have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) y
  have eq : coordinate c η (c x) = coordinate c β (c x) := by
    rw [coordinate_transition c d hc hd η ht,coordinate_transition c d hc hd β ht,hv,he]
  rw [← restore_section η x,← restore_section β x,eq]

variable [FiniteDimensional ℝ E] {Y : Set M}
    {θ : Section (E := E) (M := M) 2} {α : Section (E := E) (M := M) 1}

def ExactNear (Y : Set M) (θ : Section (E := E) (M := M) 2)
    (α : Section (E := E) (M := M) 1) : Prop :=
  ∃ V : Set M, IsOpen V ∧ Y ⊆ V ∧
    ∀ (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))),
      ∀ x ∈ V, θ x = (2 * Real.pi)⁻¹ • ManifoldExteriorDerivative.d C α x

theorem exact_of_charts (hs : Smooth α)
    (hd : ∀ y ∈ Y, ∀ᶠ z in 𝓝 (chartAt E y y), coordinate (chartAt E y) θ z =
      (2 * Real.pi)⁻¹ • extDeriv (coordinate (chartAt E y) α) z) :
    ExactNear Y θ α := by
  let V : Set M := {x | ∃ y : M, x ∈ (chartAt E y).source ∧
    coordinate (chartAt E y) θ (chartAt E y x) =
    (2 * Real.pi)⁻¹ • extDeriv (coordinate (chartAt E y) α) (chartAt E y x)}
  refine ⟨interior V,isOpen_interior,?_,?_⟩
  · intro y hy
    apply mem_interior_iff_mem_nhds.mpr
    let e := chartAt E y
    have h := mem_chart_source E y
    filter_upwards [e.open_source.eventually_mem h,
      (e.continuousAt h).eventually (hd y hy)] with x hx hz
    exact ⟨y,hx,hz⟩
  intro C x hx
  obtain ⟨y,hy,he⟩ := (show x ∈ V from interior_subset hx)
  rw [← hs.d_chart C y ((chartAt E y).map_source hy)] at he
  exact equal_at (β := fun z => (2 * Real.pi)⁻¹ • ManifoldExteriorDerivative.d C α z) hy he

/-- A version in the space of ANNS smooth forms with no cover parameter. -/
theorem ExactNear.smoothD [SigmaCompactSpace M] (h : ExactNear Y θ α) (hs : Smooth α) :
    ∃ (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
      (f : SmoothForms (m := 1) C) (V : Set M), scalarForm C f = α ∧ IsOpen V ∧ Y ⊆ V ∧
        ∀ x ∈ V, θ x = (2 * Real.pi)⁻¹ • scalarForm C (ManifoldExteriorDerivative.smoothD C f) x := by
  obtain ⟨C⟩ := SmoothBundle.nonempty_adaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  obtain ⟨f,hf⟩ := hs.realize C
  obtain ⟨V,ho,hy,he⟩ := h
  refine ⟨C,f,V,hf,ho,hy,?_⟩
  rw [smoothD_scalarForm,hf]
  exact he C

end DivisorNeighborhoods.Primitive
