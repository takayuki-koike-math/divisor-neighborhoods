module

public import Bridges.Normalized.ForumFiniteness
public import Bridges.Normalized.StripPull
public import Bridges.Normalized.Propagate

/-!
# Theorem 1.2 for one parameter in the Baire intersection of §3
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

/-- All three assertions hold for one and the same surface.
The choice within the Baire intersection allows the small-cycle
proof of the last assertion, without the general hedgehog theorem. -/
theorem theorem_1_2_v7 :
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
      BoundedPSH (tubes.radial z) (pshRestriction k) := by
  obtain ⟨W,k,hw,hi,hr,h⟩ := lemma_3_1_and_density
  let := charts.pure.charted
  let : ∀ z, ChartedSpace (H 2) (Fiber z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (Fiber z) := fun z => (k z).complex ∞
  obtain ⟨B,hB,hG,_⟩ := h
  obtain ⟨z,hz,hc⟩ := select_cycles (goodSet B.radius (fun _ => StrongBoundary))
    (fun j => (hG j).1) (fun j => (hG j).2.2)
  have he : range (inclusion.total z) = domain ∩ charts.projection ⁻¹' {(z : ℂ)} := by
    rw [parameter_level]
    exact interiors z
  have hm := marking.identify_fiber inclusion open_domain he (hw z) (hi z)
  have ht := mt (torsionNormal_iff z).mp hc.1
  have hu := ((hr z).infinite_iff_top (k z)).mpr
    (charts.infinite_type inclusion open_domain he (hw z) (hi z) ht)
  have hs := tubes.square z
  have hb := (hasBasis_iff_mem_goodSet B.radius (fun _ => StrongBoundary) z
    (B.continuous_radius z) (B.nonneg_radius z) (B.compact_radius z)).mpr hz
  have heq : {x | B.radius z x = 0} = tubes.curve z :=
    (B.zero_set z).trans (hB z)
  have hβ : ¬ FlatNeighborhood (tubes.curve z) := by
    intro hflat
    obtain ⟨V,hV,hv,hex⟩ := hflat.exclusion (B.radius z)
    obtain ⟨U,hU,hsub⟩ := hb V hV (by rw [heq]; exact hv)
    exact hex U hU hsub
  obtain ⟨hco,hno⟩ := tubes.surface z
  have hsm := (hr z).smooth (k z)
  refine ⟨z,W z,k z,hw z,hi z,hr z,hco,hno,hs,hsm,normal_chern hm,
    hu,hβ,hc.1,ht,hm.not_linearizable hsm hβ,?_,?_⟩
  · intro V ho hv
    obtain ⟨U,hU,hV⟩ := hb V ho (by rw [heq]; exact hv)
    exact ⟨U,⟨hU.isOpen,hU.connected,(show tubes.curve z ⊆ U by rw [← heq]; exact hU.contains),
      hU.compact,
      hU.boundaryConnected,hU.boundaryCondition⟩,hV⟩
  · apply bound_of_finite (k z) (tubes.radial z) hs.geometry.1 hs.geometry.2.nonempty
    intro V ho hv Φ hcont hp x hx
    obtain ⟨T,hT⟩ := strip_test (k z) ho hv hcont hp hm
    obtain ⟨a,ha,ha'⟩ := hT x hx
    rw [← ha']
    exact finite_strip T (finite_by_cycles T hc) a ha

end DivisorNeighborhoods.Gamma.Family.Tubes
