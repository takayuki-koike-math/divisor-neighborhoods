module

public import Bridges.Normalized.TubeKahler
public import Bridges.Normalized.NoPseudoconvex
public import Bridges.Normalized.RestrictGamma
public import Bridges.Normalized.Component

/-!
# The two consequences following Theorem 1.2

Use the form from the last paragraph of §3. On a small neighborhood the
restriction of the divisor line is unitary flat along the elliptic curve.
A relatively compact locally pseudoconvex neighborhood would give a flat
neighborhood by Theorem 1.1, contrary to class (γ).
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

open StripPotential

/-- The same open surface carries the Kähler form and excludes every
relatively compact locally pseudoconvex open neighborhood of the curve. -/
def NeighborhoodConclusion {z : Circle} [ChartedSpace (H 2) (Fiber z)]
    [IsManifold 𝓘(ℂ,H 2) ∞ (Fiber z)] (C : Set (Fiber z)) : Prop :=
  ∃ W : TopologicalSpace.Opens (Fiber z), C ⊆ W ∧ IsConnected (W : Set (Fiber z)) ∧
    let q := Trace.OnOpen.pure 2 W
    letI := q.charted
    letI := q.complex ∞
    (∃ g : Kahler.Background (H 2) W, g.IsKahler ∧
      ∀ i (x : W), x.val ∈ region z i →
        g.coeff x x = stripForm i x.val) ∧
    ∀ Ω : TopologicalSpace.Opens W, Shrink.inside W C ⊆ Ω →
      IsCompact (closure (Ω : Set W)) → ¬ Trace.LocallyPseudoconvex 2 Ω

theorem neighborhood_of_gamma {z : Circle} {A : Atlas (Fiber z)} {k : A.Pure 2}
    (hw : A.Regular charts.atlas (inclusion.total z))
    (hi : Immersive k charts.pure (inclusion.total z))
    (hr : SquareRetraction A (tubes.curve z)) :
    letI := k.charted
    letI := k.complex ∞
    InfiniteType (tubes.curve z) → ¬ FlatNeighborhood (tubes.curve z) →
    HasBasis (tubes.radial z) StrongBoundary → NeighborhoodConclusion (tubes.curve z) := by
  let := k.charted
  let := k.complex ∞
  intro hin hn hb
  let : SecondCountableTopology (Fiber z) :=
    (inclusion.embedding.comp (tubes.embedding z)).secondCountableTopology
  obtain ⟨V,hV,hg⟩ := kahler_neighborhood hw hi
  obtain ⟨U,hU,hu⟩ := hb V V.isOpen hV
  let W : TopologicalSpace.Opens (Fiber z) := ⟨U,hU.isOpen⟩
  have hW : tubes.curve z ⊆ W := hU.contains
  let : ConnectedSpace W := isConnected_iff_connectedSpace.mp hU.connected
  let : NoncompactSpace W := by
    constructor
    intro h
    have hc : IsClosed U := (isCompact_iff_compactSpace.mpr (show CompactSpace W from ⟨h⟩)).isClosed
    obtain ⟨x,hx⟩ := hU.boundaryConnected.nonempty
    rw [hU.isOpen.frontier_eq,hc.closure_eq] at hx
    exact hx.2 hx.1
  obtain ⟨g,hk,he⟩ := hg W (subset_closure.trans hu)
  have hform := kahler_onOpen g hk
  refine ⟨W,hW,hU.connected,?_⟩
  let q := Trace.OnOpen.pure 2 W
  let := q.charted
  let := q.complex ∞
  obtain ⟨g',hk',he'⟩ := hform
  refine ⟨⟨g',hk',fun i x hx => ?_⟩,?_⟩
  · rw [he']
    exact he i x hx
  · have r := hr.onOpen k W hW
    obtain ⟨hs,hp⟩ := r.submanifold
    have hc := MarkedFiber.connected r
    have hcomp := Shrink.compact hW (tubes.square z).geometry.1
    obtain ⟨ht,hf⟩ := hr.gamma_onOpen k W hW hin hn
    exact Trace.no_locally_pseudoconvex q hc
      (no_pseudoconvex_neighborhood q hcomp hc hs hp hk' (r.smooth q) ht hf)

/-- Theorem 1.2 and both neighborhood conclusions for that very pair. -/
theorem theorem_1_2_with_neighborhood :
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
      BoundedPSH (tubes.radial z) (pshRestriction k) ∧
      NeighborhoodConclusion C := by
  obtain ⟨z,A,k,hw,hi,hr,hco,hno,h⟩ := theorem_1_2_anns
  let := k.charted
  let := k.complex ∞
  obtain ⟨hs,hsm,hN,hd,hd',hγ,hu,hβ,hz,ht,hl,hb,hp⟩ := h
  exact ⟨z,A,k,hw,hi,hr,hco,hno,hs,hsm,hN,hd,hd',hγ,hu,hβ,hz,ht,hl,hb,hp,
    neighborhood_of_gamma hw hi hr hu hβ hb⟩

end DivisorNeighborhoods.Gamma.Family.Tubes
