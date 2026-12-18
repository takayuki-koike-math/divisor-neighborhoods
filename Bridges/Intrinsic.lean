module

public import Bridges.ClosedKahler
public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth

/-!
# Kähler forms in the ANNS smooth form space

ANNS supplies smoothness, transition, and commutation of pullback with
exterior differentiation. The input is a smooth scalar two-form on the
tangent bundle, positive of real type (1,1) and closed under ANNS d.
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
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M]

open ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents Bundle
local instance realStructure : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M

/-- A Kähler form, in the space of smooth ANNS forms. The adapted centers
are part of the definition of that space. -/
structure Form (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] where
  centers : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))
  smoothForm : SmoothForms (m := 2) centers
  pos : ∀ z : M, Positive (coordinate (chartAt E z) (scalarForm centers smoothForm) (chartAt E z z))
  closed : ManifoldExteriorDerivative.d centers (scalarForm centers smoothForm) = 0

namespace Form

variable (Ω : Form E M)

def sectionForm : Section (E := E) (M := M) 2 := scalarForm Ω.centers Ω.smoothForm

def localForm (z : M) := coordinate (chartAt E z) Ω.sectionForm

theorem smooth (z : M) : ContDiffOn ℝ ∞ (Ω.localForm z) (chartAt E z).target :=
  ManifoldExteriorDerivative.pullback_smooth Ω.centers (chartAt E z).symm Ω.sectionForm
    (chartAt E z).open_target contMDiffOn_chart_symm (coordinate_smooth Ω.centers Ω.smoothForm)

theorem d_zero (z : M) {y : E} (hy : y ∈ (chartAt E z).target) :
    extDeriv (Ω.localForm z) y = 0 := by
  have hd := ManifoldExteriorDerivative.pullback_d Ω.centers (chartAt E z).symm
    (scalarForm Ω.centers Ω.smoothForm) (chartAt E z).open_target contMDiffOn_chart_symm
    (coordinate_smooth Ω.centers Ω.smoothForm) hy
  rw [Ω.closed] at hd
  exact hd

theorem transport (z y : M) (hz : z ∈ (chartAt E y).source) :
    Ω.localForm z (chartAt E z z) =
      (Ω.localForm y (chartAt E y z)).compContinuousLinearMap (change E z y) := by
  have hs := mem_chart_source E z
  let t := (chartAt E z).symm.trans (chartAt E y)
  have ht : chartAt E z z ∈ t.source :=
    ⟨(chartAt E z).map_source hs,by
      change (chartAt E z).symm (chartAt E z z) ∈ (chartAt E y).source
      rwa [(chartAt E z).left_inv hs]⟩
  have he : t (chartAt E z z) = chartAt E y z := congrArg (chartAt E y) ((chartAt E z).left_inv hs)
  have h := coordinate_transition (chartAt E z) (chartAt E y)
    (IsManifold.chart_mem_maximalAtlas z) (IsManifold.chart_mem_maximalAtlas y) Ω.sectionForm ht
  rw [show (chartAt E z).symm.trans (chartAt E y) (chartAt E z z) = _ from he] at h
  exact h

def toBackground : Background E M where
  coeff z := Ω.localForm z ∘ chartAt E z
  pos := Ω.pos
  cont z := ((Ω.smooth z).continuousOn.continuousAt
    ((chartAt E z).open_target.mem_nhds ((chartAt E z).map_source (mem_chart_source E z)))).comp
      ((chartAt E z).continuousAt (mem_chart_source E z))
  transport := Ω.transport

theorem local_eq (z : M) :
    Ω.toBackground.coeff z ∘ (chartAt E z).symm =ᶠ[𝓝 (chartAt E z z)] Ω.localForm z := by
  filter_upwards [(chartAt E z).open_target.mem_nhds
    ((chartAt E z).map_source (mem_chart_source E z))] with y hy
  exact congrArg (Ω.localForm z) ((chartAt E z).right_inv hy)

theorem isKahler : Ω.toBackground.IsKahler where
  smooth z := ((Ω.smooth z).contDiffAt ((chartAt E z).open_target.mem_nhds
    ((chartAt E z).map_source (mem_chart_source E z)))).congr_of_eventuallyEq (Ω.local_eq z)
  closed z := (Ω.local_eq z).extDeriv_eq.trans
    (Ω.d_zero z ((chartAt E z).map_source (mem_chart_source E z)))

end Form
end DivisorNeighborhoods.Kahler
