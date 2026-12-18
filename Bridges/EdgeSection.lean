module

public import Bridges.EdgeConnection

/-!
# A closed smooth ANNS two-form on the entire manifold

Compute the normalized curvature on true tangent vectors. The local
potential formula holds across the zero set. Each choice of adapted centers
gives the identical underlying section and zero exterior derivative.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Reference
open Filter Set Kahler Ueda
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y U : Set M} {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) {μ : ℕ}

open Exterior ANNS ManifoldExteriorDerivative ManifoldSimplexCurrents Bundle
local instance realStructure : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M

def curvatureForm (H : Reference L) : Section (E := E) (M := M) 2 :=
  fun x => (H.curvature cover x).compContinuousLinearMap (chartDifferential E x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem curvatureForm_off (H : Reference L) (D : Equations Y L) {x : M} (hx : x ∉ Y) :
    H.curvatureForm cover x = leviForm E (H.weight cover D) x := by
  rw [curvatureForm,H.curvature_off cover D hx]
  rfl

variable {c : OpenPartialHomeomorph M E} {z : E} {i : J}

omit [FiniteDimensional ℝ E] in
theorem curvature_coordinate (H : Reference L) (hc : c ∈ atlas E M) (hz : z ∈ c.target)
    (ht : AnalyticAt ℂ (chartAt E (c.symm z) ∘ c.symm) z) (hi : c.symm z ∈ W i) :
    coordinate c (H.curvatureForm cover) z =
      Connection.ddc (H.frameWeight i ∘ c.symm) z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let x := c.symm z
  let d := chartAt E x
  let t := d ∘ c.symm
  have hx : x ∈ d.source := mem_chart_source E x
  have hc' : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := IsManifold.subset_maximalAtlas hc
  have hd : fderiv ℝ t z = (chartDifferential E x).comp
      (ChartTangentMaps.inverseTangent c z) :=
    chart_comp_fderiv d (IsManifold.chart_mem_maximalAtlas x) c.symm hx
      ((ChartTangentMaps.chart_mdifferentiable c hc').mdifferentiableAt_symm hz)
  have he : H.frameWeight i ∘ c.symm =ᶠ[𝓝 z] localFn E (H.frameWeight i) x ∘ t := by
    filter_upwards [(c.continuousAt_symm hz).eventually (d.open_source.eventually_mem hx)]
      with y hy
    exact congrArg (H.frameWeight i) (d.left_inv hy).symm
  rw [Connection.ddc_congr he,Connection.ddc_pullback ht (H.frameWeight_smooth hi).two]
  change (H.curvature cover x).compContinuousLinearMap
    ((chartDifferential E x).comp (ChartTangentMaps.inverseTangent c z)) =
    (levi E (H.frameWeight i) x).compContinuousLinearMap (fderiv ℝ t z)
  rw [H.curvature_frame cover hi,hd]

omit [FiniteDimensional ℝ E] in
theorem curvature_near (H : Reference L) (y : M) (hz : z ∈ (chartAt E y).target)
    (hi : (chartAt E y).symm z ∈ W i) :
    coordinate (chartAt E y) (H.curvatureForm cover) =ᶠ[𝓝 z]
      Connection.ddc (localFn E (H.frameWeight i) y) := by
  let c := chartAt E y
  filter_upwards [c.open_target.eventually_mem hz,
    (c.continuousAt_symm hz).eventually ((L.isOpen i).eventually_mem hi)] with u hu hi'
  apply H.curvature_coordinate cover (chart_mem_atlas E y) hu _ hi'
  have ht := Gluing.analytic_change (c.map_target hu) (mem_chart_source E (c.symm u))
  rwa [show chartAt E y (c.symm u) = u from c.right_inv hu] at ht

omit [FiniteDimensional ℝ E] in
theorem curvature_smooth_closed (H : Reference L) (y : M)
    (hz : z ∈ (chartAt E y).target) :
    ContDiffAt ℝ ∞ (coordinate (chartAt E y) (H.curvatureForm cover)) z ∧
    extDeriv (coordinate (chartAt E y) (H.curvatureForm cover)) z = 0 := by
  let c := chartAt E y
  obtain ⟨i,hi⟩ := cover (c.symm z)
  have he := H.curvature_near cover y hz hi
  have hs := (H.frameWeight_smooth hi).overlap (c.map_target hz)
  rw [show chartAt E y (c.symm z) = z from c.right_inv hz] at hs
  obtain ⟨h₁,h₂⟩ := Gluing.smooth_ddc hs
  exact ⟨h₁.congr_of_eventuallyEq he,he.extDeriv_eq.trans h₂⟩

/-- The global section is a smooth closed ANNS form for every choice of
adapted centers. -/
theorem curvature_anns (H : Reference L)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) :
    (∃ f : SmoothForms (m := 2) A, scalarForm A f = H.curvatureForm cover) ∧
      ManifoldExteriorDerivative.d A (H.curvatureForm cover) = 0 := by
  let η := H.curvatureForm cover
  have ha (j : A.Index) : ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target := by
    intro z hz
    exact (H.curvature_smooth_closed cover (A.point j) hz.1).1.contDiffWithinAt
  refine ⟨⟨ofScalarSection A η ha,scalarForm_ofScalarSection A η ha⟩,?_⟩
  funext x
  have hx := (chartAt E x).map_source (mem_chart_source E x)
  have hh := (ManifoldExteriorDerivative.pullback_d A (chartAt E x).symm η
    (chartAt E x).open_target contMDiffOn_chart_symm ha hx).symm
  change coordinate (chartAt E x) (ManifoldExteriorDerivative.d A η) (chartAt E x x) =
    extDeriv (coordinate (chartAt E x) (H.curvatureForm cover)) (chartAt E x x) at hh
  rw [(H.curvature_smooth_closed cover x hx).2] at hh
  rw [← restore_section (ManifoldExteriorDerivative.d A η) x,hh]
  rfl

end DivisorNeighborhoods.Reference
