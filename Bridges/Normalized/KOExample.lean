module

public import Bridges.Normalized.CurveFiniteness
public import Bridges.Normalized.Recurrence

/-!
# Theorem 1.2 with only the one-variable dynamical input for (3)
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

/-- On the very same parameter and tube as (1) and (2), finiteness
and the neighborhood bound follow from the dynamical input alone. -/
theorem theorem_1_2_from_dynamics :
    ∃ z : Circle, ∃ A : Atlas (Fiber z), ∃ k : A.Pure 2,
      A.Regular charts.atlas (inclusion.total z) ∧
      Immersive k charts.pure (inclusion.total z) ∧
      SquareRetraction A (tubes.curve z) ∧
      ConnectedSpace (Fiber z) ∧ NoncompactSpace (Fiber z) ∧
      letI := k.charted
      letI := k.complex ∞
      let C := tubes.curve z
      SquareCurve C ∧ Smooth C ∧ NormalChernZero z ∧
      InfiniteType C ∧ ¬ FlatNeighborhood C ∧
      ¬ RootParameter z ∧ ¬ TorsionNormal z ∧ ¬ Linearizable z ∧
      HasBasis (tubes.radial z) StrongBoundary ∧
      ((¬ RootParameter z → ¬ Linearizable z → PerezMarco z) →
        BoundedPSH (tubes.radial z) (pshRestriction k)) := by
  obtain ⟨z,A,k,hw,hi,hr,hc,hn,h⟩ := theorem_1_2
  let := k.charted
  let := k.complex ∞
  obtain ⟨hs,hm,hN,hu,hf,hz,ht,hl,hb,ha⟩ := h
  refine ⟨z,A,k,hw,hi,hr,hc,hn,hs,hm,hN,hu,hf,hz,ht,hl,hb,?_⟩
  intro hp
  have he : range (inclusion.total z) = domain ∩ charts.projection ⁻¹' {(z : ℂ)} := by
    rw [parameter_level]
    exact interiors z
  have hpair := marking.identify_fiber inclusion open_domain he hw hi
  exact ha fun h₁ h₂ => koike_ogawa_finite k (hp h₁ h₂).forward hpair

end DivisorNeighborhoods.Gamma.Family.Tubes
