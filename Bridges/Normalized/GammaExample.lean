module

public import Bridges.Normalized.TubeNormal

/-!
# Lemma 3.1 and Theorem 1.2 on the constructed family

Select the parameter by the Baire argument of §3. Parts (1) and (2)
require no external geometric or dynamical hypotheses. Keep the
finiteness implication of Koike–Ogawa 1.5 separate.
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

theorem lemma_3_1_and_density :
    ∃ W : ∀ z, Atlas (Fiber z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular charts.atlas (inclusion.total z)) ∧
    (∀ z, Immersive (k z) charts.pure (inclusion.total z)) ∧
    (∀ z, SquareRetraction (W z) (tubes.curve z)) ∧
    letI := charts.pure.charted
    letI : ∀ z, ChartedSpace (H 2) (Fiber z) := fun z => (k z).charted
    letI : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (Fiber z) := fun z => (k z).complex ∞
    ∃ C : ClosedTubes Fiber Closed, (∀ z, C.curve z = tubes.curve z) ∧
    let G := goodSet C.radius (fun _ => StrongBoundary)
    (∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j) ∧
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (tubes.curve z) ∧ ConnectedSpace (Fiber z) ∧ NoncompactSpace (Fiber z) ∧
      InfiniteType (tubes.curve z) ∧ ¬ FlatNeighborhood (tubes.curve z) ∧
      HasBasis (C.radius z) StrongBoundary ∧ ¬ Linearizable z} :=
  Family.first_two inclusion domain open_domain interiors

/-- The example in (1) and (2), with the defining properties of the
domains in (2) written out. The normal class is integral. -/
theorem first_two :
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
      ∀ V : Set (Fiber z), IsOpen V → C ⊆ V →
        ∃ U : Set (Fiber z), IsOpen U ∧ IsConnected U ∧ C ⊆ U ∧
          IsCompact (closure U) ∧ closure U ⊆ V ∧ IsConnected (frontier U) ∧
          StrongBoundary U := by
  obtain ⟨W,k,hw,hi,hr,h⟩ := lemma_3_1_and_density
  let := charts.pure.charted
  let : ∀ z, ChartedSpace (H 2) (Fiber z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (Fiber z) := fun z => (k z).complex ∞
  obtain ⟨B,hB,_,hd⟩ := h
  obtain ⟨z,hz,ht,hs,hc,hn,hu,hf,hb,hl⟩ := hd.nonempty
  have he : range (inclusion.total z) = domain ∩ charts.projection ⁻¹' {(z : ℂ)} := by
    rw [parameter_level]
    exact interiors z
  have hm := marking.identify_fiber inclusion open_domain he (hw z) (hi z)
  refine ⟨z,W z,k z,hw z,hi z,hr z,hc,hn,hs,(hr z).smooth (k z),normal_chern hm,
    hu,hf,hz,ht,hl,?_⟩
  intro V ho hv
  have heq : {x | B.radius z x = 0} = tubes.curve z :=
    (B.zero_set z).trans (hB z)
  obtain ⟨U,hU,hV⟩ := hb V ho (by rw [heq]; exact hv)
  exact ⟨U,hU.isOpen,hU.connected,heq ▸ hU.contains,hU.compact,hV,hU.boundaryConnected,
    hU.boundaryCondition⟩


/-- The remaining use of Koike–Ogawa 1.5 is stated for the chosen
parameter on this same open tube. Finiteness on the curve gives the
bound on a neighborhood by compactness and continuity. -/
theorem theorem_1_2 :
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
      ((¬ RootParameter z → ¬ Linearizable z →
        ∀ V : Set (Fiber z), IsOpen V → C ⊆ V →
        ∀ Φ : Fiber z → WithTop ℝ, ContinuousOn Φ V → pshRestriction k (V \ C) Φ →
        ∀ y ∈ C, Φ y ≠ ⊤) → BoundedPSH (tubes.radial z) (pshRestriction k)) := by
  obtain ⟨z,A,k,hw,hi,hr,hc,hn,h⟩ := first_two
  let := k.charted
  let := k.complex ∞
  obtain ⟨hs,hm,hN,hu,hf,hz,ht,hl,hb⟩ := h
  refine ⟨z,A,k,hw,hi,hr,hc,hn,hs,hm,hN,hu,hf,hz,ht,hl,?_,?_⟩
  · intro V ho hv
    obtain ⟨U,hU,hu',hsub,hk,he,hf',hst⟩ := hb V ho hv
    exact ⟨U,⟨hU,hu',hsub,hk,hf',hst⟩,he⟩
  · intro hko
    exact bound_of_finite k (tubes.radial z) hs.geometry.1 hs.geometry.2.nonempty (hko hz hl)
end DivisorNeighborhoods.Gamma.Family.Tubes
