module

public import Bridges.TraceSublevelHarmonicV7

/-!
# The Dirichlet problem for the actual load on each regular sublevel

The right hand side in the tensor calculation is Λddᶜu. The weak
equation for the Laplacian uses 4π times that scalar.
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
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [ChartedSpace (H n) X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {grad : smoothTests (H n) X →ₗ[ℝ] Lp Z 2 μ}
    {U : Set X} {P : SteinPotential n U} {rhs : Lp ℝ 2 μ}

/-- Pass from the test equation for the sublevel gradient to the
weak equation on the full graph of Lemma 2.1. -/
theorem sublevel_weak {l : ℕ} {v : P.space (localTest grad U) l}
    (hv : OnSublevel μ P rhs (localTest grad U) l v)
    {b : Lp ℝ 2 μ} (hb : (b,v.val.val) ∈ dirichletGraph μ grad (P.sublevel l)) :
    WeakPoisson (dirichletGraph μ grad (P.sublevel l)) ((4 * Real.pi) • rhs) (b,v.val.val) := by
  have ho := (P.sublevel_open l).measurableSet
  apply (weak_poisson_iff_tests μ grad ho _ _).mpr
  refine ⟨hb,fun t ht => ?_⟩
  have hu : t ∈ testsIn (H n) U := fun _ hx => (ht hx).1
  rw [← test_inner μ ho _ ht,test_inner μ P.opened.measurableSet _ hu]
  refine (hv ⟨t,hu⟩ ht).trans (congrArg Neg.neg ?_)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (4 * Real.pi) rhs)] with x hx
  rw [hx,Pi.smul_apply,smul_eq_mul]

end DivisorNeighborhoods.Trace.Tensor
