module

public import Bridges.TraceZeroTraceV7

/-!
# The two weak equations on a finite sublevel of Lemma 2.3

Subtract the localized solution of Lemma 2.1. Both right hand sides
have exactly the same factor 4π, so the difference is harmonic there.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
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
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    [IsManifold 𝓘(ℂ,H n) ∞ X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame m Z)
    {Ω : TopologicalSpace.Opens X} (s : SteinCover n Ω) (j : s.ι)
    {P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X))}
    {u : Lp ℝ 2 μ × Lp Z 2 μ} {d : Lp ℝ 2 μ}

theorem sublevel_harmonic (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    (l : ℕ) (v : P.space (localTest F.grad ((Ω : Set X) ∩ (s.V j : Set X))) l)
    (hv : OnSublevel μ P ((F.operators s j).rhs d u) (localTest F.grad ((Ω : Set X) ∩ (s.V j : Set X))) l v)
    {b : Lp ℝ 2 μ} (hb : (b,v.val.val) ∈ dirichletGraph μ F.grad (P.sublevel l)) :
    ∀ t ∈ testsIn (H n) (P.sublevel l),
      ⟪b - ((F.operators s j).cut u).1,MetricFrame.laplaceTest m t⟫_ℝ = 0 := by
  intro t ht
  let a : testsIn (H n) ((Ω : Set X) ∩ (s.V j : Set X)) := ⟨t,Set.Subset.trans ht inter_subset_left⟩
  have h₁ := F.green_graph (Ω := ⟨P.sublevel l,P.sublevel_open l⟩)
    (u := (b,v.val.val)) hb t
  have h₂ := F.green_graph (Ω := ⟨((Ω : Set X) ∩ (s.V j : Set X)),Ω.isOpen.inter (s.V j).isOpen⟩)
    (u := (F.operators s j).cut u) ((F.operators s j).graph hu.1) t
  have he : ⟪v.val.val,F.grad t⟫_ℝ = ⟪((F.operators s j).cut u).2,F.grad t⟫_ℝ :=
    (hv a ht).trans ((F.operators s j).test_equation hu a).symm
  rw [inner_sub_left,sub_eq_zero]
  exact neg_injective (h₁.symm.trans (he.trans h₂))

end DivisorNeighborhoods.Trace.Tensor
