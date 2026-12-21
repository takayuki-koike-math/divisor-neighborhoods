module

public import Bridges.TraceDegreeIdentificationV7

/-!
# Smooth comparison with a locally constant cocycle near the support
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Set Filter
open scoped Topology Manifold ContDiff

/-- On an open refinement covering Y the smooth change of frame `a`
makes every transition function locally constant. -/
structure SmoothFlatNear {n : ℕ} {X J : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {U : J → Set X} (L : Flat.LineCocycle (E := H n) U) (Y : Set X) where
  I : Type
  V : I → Set X
  opened : ∀ i, IsOpen (V i)
  cover : Y ⊆ ⋃ i, V i
  p : I → J
  sub : ∀ i, V i ⊆ U (p i)
  a : I → X → ℂ
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ (a i) (V i)
  ne : ∀ i x, x ∈ V i → a i x ≠ 0
  constant : ∀ i j x, x ∈ V i → x ∈ V j →
    ∃ c : ℂ, ∀ᶠ y in 𝓝 x, (a i y)⁻¹ * L.g (p i) (p j) y * a j y = c

end DivisorNeighborhoods.Trace
