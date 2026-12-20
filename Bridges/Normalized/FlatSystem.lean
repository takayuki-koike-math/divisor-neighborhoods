module

public import Bridges.Normalized.SuspensionTube

/-!
# Exact unitary equations on the suspended curve

An ANNS system with exact transition equations gives the flat neighborhood
used at the end of the proof of Theorem 1.2 in v7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.MarkedFiber
open ANNS.ChapterIII ComplexTangent ComplexGeometry Set
open ANNS.ChapterIV.SmoothCurve
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

theorem connected {X : Type} [TopologicalSpace X] {A : Atlas X} {C : Set X}
    (h : SquareRetraction A C) : IsConnected C := by
  obtain ⟨_,_,_,hs,_,rfl⟩ := h
  exact SquareCurve.geometry ⟨hs.toEmbedding.embedding.toHomeomorph⟩ |>.2

theorem flat_of_system {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] {C : Set X} (hs : Smooth C)
    (h : ∃ (J : Type) (Ω : Set X) (S : System C J Ω),
      ∀ i j x, x ∈ S.domain i ∩ S.domain j →
        S.transition i j x * S.coord j x = S.coord i x) : FlatNeighborhood C := by
  obtain ⟨J,Ω,S,he⟩ := h
  let t := Ueda.Flat.Cocycle.ofComplex S.domain S.transition
    (fun i j x hi hj => S.unit_norm i j x ⟨hi,hj⟩)
    S.locally_constant
    (fun i j k x hi hj hk => S.cocycle i j k x ⟨⟨hi,hj⟩,hk⟩)
  refine ⟨J,SurfaceModel.transverse hs S,t,S.covers,?_⟩
  intro i j x hi hj
  change S.coord i x = t.toComplex S.domain i j x * S.coord j x
  rw [t.toComplex_on S.domain i j x hi hj]
  exact (he i j x ⟨hi,hj⟩).symm

end DivisorNeighborhoods.Gamma.MarkedFiber
