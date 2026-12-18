module

public import Bridges.PrimitiveV7Tangent

/-!
# Local smoothness and the ANNS exterior derivative

Smoothness at a point in a single chart propagates to every chart there.
This also allows a connection to be cut off without prescribing any data
for it away from the divisor.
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

/-- Smooth in one chart at the given point. -/
def Regular (η : Section (E := E) (M := M) p) (x : M) : Prop :=
  ∃ y : M, x ∈ (chartAt E y).source ∧
    ContDiffAt ℝ ∞ (coordinate (chartAt E y) η) (chartAt E y x)

/-- Smooth in all charts of the chosen atlas of centered charts. -/
def Smooth (η : Section (E := E) (M := M) p) : Prop :=
  ∀ y : M, ∀ z ∈ (chartAt E y).target, ContDiffAt ℝ ∞ (coordinate (chartAt E y) η) z

theorem Regular.chart (y : M) {z : E} (hz : z ∈ (chartAt E y).target)
    (h : Regular η ((chartAt E y).symm z)) :
    ContDiffAt ℝ ∞ (coordinate (chartAt E y) η) z := by
  obtain ⟨w,hw,hη⟩ := h
  let c := chartAt E y
  let d := chartAt E w
  let t := c.symm.trans d
  have ht : z ∈ t.source := ⟨hz,hw⟩
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) y
  have hd := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) w
  have hs : ContDiffAt ℝ ∞ t z := (SmoothChartLocalLp.transition_smooth c d hc hd).contDiffAt
    (t.open_source.mem_nhds ht)
  apply (FormPullback.pullback_contDiffAt t (coordinate d η) hs hη).congr_of_eventuallyEq
  filter_upwards [t.open_source.eventually_mem ht] with u hu
  exact coordinate_transition c d hc hd η hu

omit [IsManifold 𝓘(ℂ,E) ∞ M] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem Smooth.add {β : Section (E := E) (M := M) p} (ha : Smooth η) (hb : Smooth β) :
    Smooth (η + β) := by
  intro y z hz
  exact (ha y z hz).add (hb y z hz)

variable [FiniteDimensional ℝ E]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℝ E] in
theorem Smooth.adapted (hs : Smooth η) (j : C.Index) :
    ContDiffOn ℝ ∞ (coordinate (C.chart j) η) (C.chart j).target :=
  fun z hz => (hs (C.point j) z hz.1).contDiffWithinAt

theorem Smooth.realize (hs : Smooth η) :
    ∃ f : SmoothForms (m := p) C, scalarForm C f = η :=
  ⟨ofScalarSection C η (hs.adapted C),scalarForm_ofScalarSection C η (hs.adapted C)⟩

theorem Smooth.d_chart (hs : Smooth η) (y : M) {z : E} (hz : z ∈ (chartAt E y).target) :
    coordinate (chartAt E y) (ManifoldExteriorDerivative.d C η) z =
      extDeriv (coordinate (chartAt E y) η) z :=
  (ManifoldExteriorDerivative.pullback_d C (chartAt E y).symm η
    (chartAt E y).open_target contMDiffOn_chart_symm (hs.adapted C) hz).symm

end DivisorNeighborhoods.Primitive
