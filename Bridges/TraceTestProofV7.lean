module

public import Bridges.TraceTestSublevelsV7

/-!
# The local tests in Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

open Coefficients Forms
variable {n : ℕ}

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]
    {κ : Kahler.Form (H n) Ω}
variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {grad : smoothTests (H n) X →ₗ[ℝ] Z}
    [SigmaCompactSpace Ω] [IsFiniteMeasure (μ.comap (Subtype.val : Ω → X))]
variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Ω]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Ω]
    {I : Type} {c : I → OpenPartialHomeomorph Ω (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    (m : Kahler.Model C (id : Ω → Ω) (μ.comap (Subtype.val : Ω → X))
      κ.toBackground (LinearEquiv.refl ℂ (H n)))

include m in
/-- In Lemma 2.3 take the gradient of the cutoff product and the
smooth representatives on regular sublevels. All the test identities,
including identification of the weak limit, follow by integration by parts. -/
theorem FiniteProblems.steinData [CompleteSpace Z] (R : Reader κ) (hn : 2 ≤ n)
    (s : SteinCover n Ω) (j : s.ι) (Q : CutoffOperators s j μ grad)
    (hχ : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (s.χ j ∘ (Subtype.val : Ω → X)))
    {u : Lp ℝ 2 μ × Z} (hu : u ∈ dirichletGraph μ grad Ω)
    {f : Ω → ℝ} (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (he : ∀ᵐ x ∂μ, ∀ h : x ∈ Ω, u.1 x = f ⟨x,h⟩)
    {v : localGradients grad ((Ω : Set X) ∩ (s.V j : Set X))}
    (hv : v.val = (Q.cut u).2)
    (J : localGradients grad ((Ω : Set X) ∩ (s.V j : Set X)) →L[ℝ] Lp ℝ 2 μ)
    (hJ : ∀ t, J (localTest grad _ t) = testInclusion μ t.val)
    {P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X))} {rhs : Lp ℝ 2 μ}
    {B : localGradients grad ((Ω : Set X) ∩ (s.V j : Set X)) →L[ℝ]
      localGradients grad ((Ω : Set X) ∩ (s.V j : Set X)) →L[ℝ] ℝ}
    (q : FiniteProblems μ κ s.weights j ((Ω : Set X) ∩ (s.V j : Set X)) grad B P rhs) :
    let w := s.weights
    let U := (Ω : Set X) ∩ (s.V j : Set X)
    Nonempty (SteinData μ n (localGradients grad U) (trace μ n) (weight μ w s.first j)
      (w.weight μ s.first j) ((localWeight μ w s.first j).comp (partition μ w s.first).into)
      (localWeight μ w s.first j (R.field μ (hess f hf))) B U P rhs (localTest grad U) v) := by
  obtain ⟨t⟩ := q.approximants R hn inter_subset_left s.first J hJ
  obtain ⟨b,hb,hcut,hagree⟩ := cut_agrees R s j Q hχ hu hf he hv J hJ
  exact t.steinData m hn rfl hcut hf hagree

end DivisorNeighborhoods.Trace.Tensor
