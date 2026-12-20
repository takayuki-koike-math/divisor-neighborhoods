module

public import Bridges.OpenBundle
public import Bridges.EdgeConnection
public import Bridges.TraceOpenMetricV7

/-!
# Restriction of the divisor metric in Theorem 1.1

The ANNS atlas of Ω and the subtype atlas share their centered charts.
In these charts the frame weights agree as germs, including at points
of the support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.OnOpen
open Set ANNS.ChapterIII ComplexTangent
open scoped Topology Manifold ContDiff
attribute [local instance] complexCharts complexStructure

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] (Ω : TopologicalSpace.Opens X)
    {I : Type} {V : I → Set X} {L : Flat.LineCocycle (E := H n) V}

theorem inclusionHolomorphic : ContMDiff 𝓘(ℂ,H n) 𝓘(ℂ,H n) ∞ (Subtype.val : Ω → X) := by
  intro x
  rw [contMDiffAt_iff]
  exact ⟨continuous_subtypeVal.continuousAt,
    (contDiffAt_id.congr_of_eventuallyEq (inclusion_germ Ω x)).contDiffWithinAt⟩

theorem inclusionSmooth : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ (Subtype.val : Ω → X) := by
  intro x
  rw [contMDiffAt_iff]
  exact ⟨continuous_subtypeVal.continuousAt,
    (contDiffAt_id.congr_of_eventuallyEq (inclusion_germ Ω x)).contDiffWithinAt⟩

/-- Restrict the line to the centered ANNS charts on Ω. -/
def restrictLine (L : Flat.LineCocycle (E := H n) V) :
    Flat.LineCocycle (E := H n) (fun i => Shrink.inside Ω (V i)) where
  isOpen i := (L.isOpen i).preimage continuous_subtypeVal
  g i j := L.g i j ∘ Subtype.val
  hol i j := (L.hol i j).comp (inclusionHolomorphic Ω).contMDiffOn Subset.rfl
  ne i j x hx := L.ne i j x.val hx
  law i j k x hx := L.law i j k x.val hx

def restrictEquations {Y : Set X} (e : Equations Y L) :
    Equations ((Subtype.val : Ω → X) ⁻¹' Y) (restrictLine Ω L) where
  w i := e.w i ∘ Subtype.val
  hol i := (e.hol i).comp (inclusionHolomorphic Ω).contMDiffOn Subset.rfl
  equation i j x hx := e.equation i j x.val hx
  support i x hx := e.support i x.val hx
  nonzero i x hx hy := by
    intro he
    apply e.nonzero i x.val hx hy
    rw [← Ω.isOpenEmbedding'.map_nhds_eq x, Filter.eventually_map]
    exact he

theorem restrictCover (cover : ∀ x : X, ∃ i, x ∈ V i) :
    ∀ x : Ω, ∃ i, x ∈ Shrink.inside Ω (V i) :=
  Shrink.covers Ω cover

def restrictReference (g : Reference L) : Reference (restrictLine Ω L) where
  r i := g.r i ∘ Subtype.val
  pos i x hx := g.pos i x.val hx
  smooth i := (g.smooth i).comp (inclusionSmooth Ω).contMDiffOn Subset.rfl
  change i j x hx := g.change i j x.val hx

/-- Compute both curvatures using the same local frame weight. -/
theorem restrict_curvature (cover : ∀ x : X, ∃ i, x ∈ V i) (g : Reference L) (x : Ω) :
    (restrictReference Ω g).curvature (restrictCover Ω cover) x = g.curvature cover x.val := by
  obtain ⟨i,hi⟩ := cover x.val
  have hi' : x ∈ Shrink.inside Ω (V i) := hi
  rw [(restrictReference Ω g).curvature_frame _ hi', g.curvature_frame _ hi]
  apply Connection.ddc_congr
  let c := chartAt (H n) x
  filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ x))] with z hz
  exact congrArg (g.frameWeight i) (inverse Ω x hz)

end DivisorNeighborhoods.Trace.OnOpen
