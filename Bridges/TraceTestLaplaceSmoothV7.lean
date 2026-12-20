module

public import Bridges.TraceLaplacianProofV7

/-!
# Smoothness of the scalar Laplacian in Lemma 2.3

Read a test as the weight of the metric with squared norm exp(−t)
in one global frame. The curvature trace calculation of §2 then gives
smoothness of the right hand side in (2.1).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.MetricFrame
open Set Filter Kahler MeasureTheory ANNS.ChapterIII ComplexTangent
open ComplexGeometry (Atlas)
open scoped Topology InnerProductSpace Manifold ContDiff NNReal ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))
    [IsManifold 𝓘(ℂ,H n) ∞ X]

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem laplacian_smooth (hn : 1 ≤ n) (hk : k.IsKahler) (t : smoothTests (H n) X) :
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (laplacian m t) := by
  let U : Unit → Set X := fun _ => univ
  have cover : ∀ x : X, ∃ i, x ∈ U i := fun x => ⟨(),mem_univ x⟩
  let L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U :=
    ⟨fun _ => isOpen_univ,fun _ _ _ => 1,fun _ _ => contMDiffOn_const,
      fun _ _ _ _ => one_ne_zero,fun _ _ _ _ _ => one_mul _⟩
  let g : Reference L :=
    ⟨fun _ x => Real.exp (-t.val x),fun _ _ _ => Real.exp_pos _,
      fun _ => (Real.contDiff_exp.contMDiff.comp t.val.contMDiff.neg).contMDiffOn,
      fun _ _ _ _ => by simp [L]⟩
  have hw (i) : g.frameWeight i = t.val := by
    funext x
    simp [Reference.frameWeight,g]
  have he : g.curvature cover = levi (H n) t.val := by
    funext x
    rw [Reference.curvature,hw]
  have hs := curvatureTrace_smooth cover g k hn hk
  rw [he] at hs
  have h : laplacian m t = fun x => (4 * Real.pi) * curvatureTrace k (levi (H n) t.val) x :=
    funext (Tensor.laplace_coefficient m hn t.val.contMDiff)
  rw [h]
  exact contMDiff_const.mul hs

end DivisorNeighborhoods.Trace.MetricFrame
