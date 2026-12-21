module

public import Bridges.AfterTheorem11

/-!
# Passing to the component containing the curve

A locally pseudoconvex neighborhood in the paragraph after Theorem 1.2
need not be connected. The boundary condition passes to a component
since it cuts out a relatively open and closed part of each Stein piece.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Set Filter Oka.Stein
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

section Component
variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {Ω U V : TopologicalSpace.Opens X}

private theorem stein_of_relatively_closed (hu : SteinManifold (H n) U n)
    (hs : V ≤ U) (hc : IsClosed {x : U | x.val ∈ V}) :
    SteinManifold (H n) V n := by
  let i : V → U := Set.inclusion hs
  have hi : Topology.IsClosedEmbedding i :=
    ⟨Topology.IsEmbedding.inclusion hs, by
      unfold i
      rw [Set.range_inclusion]
      exact hc⟩
  refine ⟨?_,?_,?_⟩
  · intro K hk
    have h := hi.isCompact_preimage (hu.convex _ (hk.image hi.continuous))
    apply h.of_isClosed_subset
    · rw [← hull_eq]
      exact (Oka.Stein.manifold (H n) V).hull_closed _
    · intro x hx f hf r hr
      exact hx f (hf.mono hs) r (fun y hy => hr _ (mem_image_of_mem i hy))
  · intro x y hxy
    obtain ⟨f,hf,he⟩ := hu.separate (i x) (i y) (fun h => hxy (hi.injective h))
    exact ⟨f,hf.mono hs,he⟩
  · intro x
    obtain ⟨e,hx,he,h'⟩ := hu.charts (i x)
    exact ⟨e,hx,he.mono hs,h'⟩

/-- Restrict the Stein neighborhoods of the boundary to the component. -/
theorem LocallyPseudoconvex.component [LocallyConnectedSpace X] (h : LocallyPseudoconvex n Ω)
    {x : X} (hx : x ∈ Ω) :
    LocallyPseudoconvex n ⟨connectedComponentIn (Ω : Set X) x,Ω.isOpen.connectedComponentIn⟩ := by
  let V : TopologicalSpace.Opens X :=
    ⟨connectedComponentIn (Ω : Set X) x,Ω.isOpen.connectedComponentIn⟩
  have hV : V ≤ Ω := connectedComponentIn_subset _ _
  have hc : closure (V : Set X) ∩ Ω ⊆ (V : Set X) := by
    have hv : IsPreconnected (V : Set X) := isPreconnected_connectedComponentIn
    have ht := hv.subset_closure (subset_inter subset_closure hV) inter_subset_left
    exact ht.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx),hx⟩
      inter_subset_right
  intro z hz
  have hb : z ∈ frontier (Ω : Set X) := by
    change z ∈ frontier (V : Set X) at hz
    rw [Ω.isOpen.frontier_eq]
    rw [V.isOpen.frontier_eq] at hz
    exact ⟨closure_mono hV hz.1,fun ho => hz.2 (hc ⟨hz.1,ho⟩)⟩
  obtain ⟨U,hu,hst⟩ := h z hb
  refine ⟨U,hu,stein_of_relatively_closed hst (inf_le_inf_right U hV) ?_⟩
  have he : {y : ↥(Ω ⊓ U) | y.val ∈ V ⊓ U} = Subtype.val ⁻¹' closure (V : Set X) := by
    ext y
    exact ⟨fun hy => subset_closure hy.1,fun hy => ⟨hc ⟨hy,y.property.1⟩,y.property.2⟩⟩
  rw [he]
  exact isClosed_closure.preimage continuous_subtypeVal

end Component

/-- On a noncompact surface the compact closure has a nonempty exterior.
The component through the connected curve would give the neighborhood
excluded by Theorem 1.1. -/
theorem no_locally_pseudoconvex {X : Type} [TopologicalSpace X] [T2Space X]
    [NoncompactSpace X] {A : ComplexGeometry.Atlas X} (p : A.Pure 2)
    {C : Set X} (hc : IsConnected C) (hn : ¬HasPseudoconvexNeighborhood p C) :
    letI := p.charted
    ∀ Ω : TopologicalSpace.Opens X, C ⊆ Ω → IsCompact (closure (Ω : Set X)) →
      ¬ LocallyPseudoconvex 2 Ω := by
  let := p.charted
  let := ChartedSpace.locallyConnectedSpace (H 2) X
  intro Ω hi hk hp
  obtain ⟨x,hx⟩ := hc.nonempty
  have hs := hc.isPreconnected.subset_connectedComponentIn hx hi
  have hk' := hk.of_isClosed_subset isClosed_closure
    (closure_mono (connectedComponentIn_subset (Ω : Set X) x))
  exact hn ⟨_,hs,isConnected_connectedComponentIn_iff.mpr (hi hx),hk',
    Set.nonempty_compl.mpr hk'.ne_univ,hp.component (hi hx)⟩

end DivisorNeighborhoods.Trace
