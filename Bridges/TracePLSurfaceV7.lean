module

public import Bridges.TracePLSourceV7
public import ANNS.ChapterIII.NormalizedSurfaceCurrents

/-!
# Integration sources in (2.8) for surface divisors

On a complex surface, the components are curves. ANNS supplies their
integration sources by normalization, also at singular points.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL.Frame
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {W : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    {e : Equations Y L} {i : I} (F : Frame e i)

theorem sources_of_surface (hn : n = 2) : F.Sources := by
  intro P _
  exact DivisorCurrent.small_sources F.patch.h F.patch.a hn.le P

/-- For the comparison with integration upstairs, normalization handles
curves and the identity handles smooth components. -/
theorem sources_of_dimension (hn : 2 ≤ n) (hs : 3 ≤ n → F.SingularSources) : F.Sources := by
  rcases hn.eq_or_lt with h | h
  · exact F.sources_of_surface h.symm
  exact F.sources (hs h)

end DivisorNeighborhoods.Trace.PL.Frame
