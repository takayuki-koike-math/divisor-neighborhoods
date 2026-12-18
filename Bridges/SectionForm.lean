module

public import Bridges.TangentWedge
public import ANNS.ChapterI.ManifoldSmoothExterior

/-!
# Kähler forms given directly on the tangent bundle

An ordinary smooth scalar section can be used without providing a
countable family of adapted centers or a representative in the ANNS
space of smooth forms. The constructed representative gives back the
specified section exactly.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Φ : M → ℝ} {U : Set M} {x : M}
open Coefficients

variable [IsManifold 𝓘(ℂ,E) ∞ M]
open ANNS.ManifoldExteriorDerivative

open ANNS.ManifoldSimplexCurrents Bundle
local instance realManifold : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M

/-- Smooth, closed and positive of real type (1,1). The coordinate tests
use only the original charts of the complex manifold. -/
structure IsKahlerSection (η : Section (E := E) (M := M) 2) : Prop where
  smooth : ∀ x : M, ContDiffOn ℝ ∞ (coordinate (chartAt E x) η) (chartAt E x).target
  positive : ∀ x : M, Positive (coordinate (chartAt E x) η (chartAt E x x))
  closed : ∀ x : M, extDeriv (coordinate (chartAt E x) η) (chartAt E x x) = 0

omit [FiniteDimensional ℂ E] in
theorem Form.isKahlerSection (Ω : Form E M) : IsKahlerSection Ω.sectionForm :=
  ⟨Ω.smooth,Ω.pos,fun x => Ω.d_zero x ((chartAt E x).map_source (mem_chart_source E x))⟩

variable {η : Section (E := E) (M := M) 2}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
theorem IsKahlerSection.adapted (h : IsKahlerSection η)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (j : A.Index) : ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target := by
  apply (h.smooth (A.point j)).mono
  intro y hy
  exact hy.1

omit [FiniteDimensional ℂ E] in
theorem IsKahlerSection.realize [SigmaCompactSpace M] (h : IsKahlerSection η) :
    ∃ Ω : Form E M, Ω.sectionForm = η := by
  obtain ⟨A⟩ := SmoothBundle.nonempty_adaptedCenters (E := E)
    (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  let f := ofScalarSection A η (h.adapted A)
  have he : scalarForm A f = η := scalarForm_ofScalarSection A η _
  have hd : ManifoldExteriorDerivative.d A η = 0 := by
    funext x
    have hx := (chartAt E x).map_source (mem_chart_source E x)
    have hh := ManifoldExteriorDerivative.pullback_d A (chartAt E x).symm η
      (chartAt E x).open_target contMDiffOn_chart_symm (h.adapted A) hx
    symm at hh
    change coordinate (chartAt E x) (ManifoldExteriorDerivative.d A η) (chartAt E x x) =
      extDeriv (coordinate (chartAt E x) η) (chartAt E x x) at hh
    rw [h.closed x] at hh
    rw [← restore_section (ManifoldExteriorDerivative.d A η) x,hh]
    rfl
  have hp : ∀ z : M, Positive (coordinate (chartAt E z) (scalarForm A f) (chartAt E z z)) :=
    he.symm ▸ h.positive
  exact ⟨⟨A,f,hp,by rw [he]; exact hd⟩,he⟩

omit [FiniteDimensional ℂ E] in
theorem section_iff [SigmaCompactSpace M] :
    IsKahlerSection η ↔ ∃ Ω : Form E M, Ω.sectionForm = η := by
  refine ⟨IsKahlerSection.realize,?_⟩
  rintro ⟨Ω,rfl⟩
  exact Ω.isKahlerSection

end DivisorNeighborhoods.Kahler
