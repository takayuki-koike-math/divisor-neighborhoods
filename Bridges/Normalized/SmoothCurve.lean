module

public import Bridges.Normalized.SurfaceModel
public import Bridges.GammaOrdersV7
public import ANNSUeda.RegularCurve

/-!
# The embedded elliptic curve in Lemma 3.1

The section of the suspension retraction is a holomorphic embedding.
Use the adapted coordinates of ANNS III.2.9 to supply the regularity
needed for the local equations of ANNS Chapter V.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Projection SurfaceModel
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

theorem SquareRetraction.smooth {X : Type} [TopologicalSpace X] {A : Atlas X}
    (k : A.Pure 2) {C : Set X} (h : SquareRetraction A C) :
    letI := k.charted
    ANNS.ChapterIV.SmoothCurve.Smooth C := by
  let := k.charted
  let := k.complex ∞
  obtain ⟨_,s,_,hs,_,rfl⟩ := h
  rintro _ ⟨x,rfl⟩
  obtain ⟨r,hr,he⟩ := hs.toEmbedding.equations_at x
  rw [k (s x),square_pure x] at hr
  obtain rfl : r = 1 := by omega
  obtain ⟨m,hm,⟨a⟩⟩ := he.frame
  change A.dim (s x) = m + 1 at hm
  rw [k (s x)] at hm
  obtain rfl : m = 1 := by omega
  let c : OpenPartialHomeomorph X (H 2) := a.e
  have hmax : c ∈ IsManifold.maximalAtlas 𝓘(ℂ,H 2) ∞ X :=
    IsManifold.subset_maximalAtlas (k.mem_atlas.mpr a.admitted)
  let d := c.transHomeomorph e.toHomeomorph
  refine ⟨d,a.mem,?_,?_,?_⟩
  · have hf : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) ∞ d d.source :=
      e.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hmax)
    intro y hy
    exact ((hf.contMDiffAt (d.open_source.mem_nhds hy)).comp y (ofPair y)).contMDiffWithinAt
  · have hi : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,H 2) ∞ d.symm d.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas hmax).comp e.symm.contDiff.contMDiff.contMDiffOn
        (fun _ hy => hy)
    intro y hy
    exact ((toPair (d.symm y)).comp y
      (hi.contMDiffAt (d.open_target.mem_nhds hy))).contMDiffWithinAt
  · intro y hy
    rw [a.locus y hy]
    exact ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩

end DivisorNeighborhoods.Gamma
