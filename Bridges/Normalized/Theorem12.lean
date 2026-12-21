module

public import Bridges.Normalized.CycleExample
public import Bridges.Normalized.GammaClass
public import Bridges.Normalized.NormalDegree

/-!
# Theorem 1.2 in the notation of ANNS
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600


attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- The example of §3 with the holomorphic normal degree and the
class of its defining system evaluated on the selected curve. -/
theorem theorem_1_2_anns :
    ∃ z : Circle, ∃ A : Atlas (Fiber z), ∃ k : A.Pure 2,
      A.Regular charts.atlas (inclusion.total z) ∧
      Immersive k charts.pure (inclusion.total z) ∧
      SquareRetraction A (tubes.curve z) ∧
      ConnectedSpace (Fiber z) ∧ NoncompactSpace (Fiber z) ∧
      letI := k.charted
      letI := k.complex ∞
      let C := tubes.curve z
      SquareCurve C ∧ Smooth C ∧ NormalChernZero z ∧
      NormalLineDegreeZero z A ∧ NormalDegreeZero z ∧ ANNSGamma C ∧
      InfiniteType C ∧ ¬ FlatNeighborhood C ∧
      ¬ RootParameter z ∧ ¬ TorsionNormal z ∧ ¬ Linearizable z ∧
      HasBasis (tubes.radial z) StrongBoundary ∧
      BoundedPSH (tubes.radial z) (pshRestriction k) := by
  obtain ⟨z,A,k,hw,hi,hr,hco,hno,h⟩ := theorem_1_2_v7
  let := k.charted
  let := k.complex ∞
  obtain ⟨hs,hsm,hN,hu,hβ,hz,ht,hl,hb,hp⟩ := h
  exact ⟨z,A,k,hw,hi,hr,hco,hno,hs,hsm,hN,hN.normalLineDegreeZero hr,
    hN.normalDegreeZero,(annsGamma_iff hsm (tubes.square z).geometry.1).mpr ⟨hu,hβ⟩,
    hu,hβ,hz,ht,hl,hb,hp⟩

end DivisorNeighborhoods.Gamma.Family.Tubes
