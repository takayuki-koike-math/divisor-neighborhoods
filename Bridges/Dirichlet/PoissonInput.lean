module

public import Bridges.TraceTestEquationV7

/-!
# Recovering the weak equation in Lemmas 2.3 and 2.2

The load is the classical Laplacian of the given smooth interior representative,
extended by zero.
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

open MetricFrame

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]
    {κ : Kahler.Form (H n) Ω}
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    [SigmaCompactSpace Ω]
variable {rX : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model rX) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model rX) ∞ X]
    {IX : Type} {cX : IX → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model rX)}
    {CX : ANNS.OrientedAtlasIntegral.OrientedCover cX}
    {kX : Kahler.Background (H n) X}
    {mX : Kahler.Model CX (id : X → X) μ kX (LinearEquiv.refl ℂ (H n))}
variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Ω]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Ω]
    {I : Type} {c : I → OpenPartialHomeomorph Ω (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    (m : Kahler.Model C (id : Ω → Ω) (μ.comap (Subtype.val : Ω → X))
      κ.toBackground (LinearEquiv.refl ℂ (H n)))

omit [T2Space X] [IsFiniteMeasureOnCompacts μ] [SigmaCompactSpace X] [SigmaCompactSpace Ω]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [ChartedSpace (H n) X] in
/-- The zero extension used in the Dirichlet graph preserves precisely the
interior square-integrability assumption of Lemma 2.3. -/
theorem memLp_interiorLaplace_iff (κ : Kahler.Form (H n) Ω) (f : Ω → ℝ) :
    MemLp (interiorLaplace κ f) 2 μ ↔
      MemLp (fun y => (4 * Real.pi) * curvatureTrace κ.toBackground (levi (H n) f) y) 2
        (μ.comap (Subtype.val : Ω → X)) := by
  have hs : (Ω : Set X).indicator (interiorLaplace κ f) = interiorLaplace κ f := by
    funext x
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,interiorLaplace,extendScalar,dite_eq_right hx]
  rw [← hs,memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    ← map_comap_subtypeVal Ω.isOpen.measurableSet,
    (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).memLp_map_measure_iff]
  have he : interiorLaplace κ f ∘ (Subtype.val : Ω → X) =
      fun y => (4 * Real.pi) * curvatureTrace κ.toBackground (levi (H n) f) y := by
    funext y
    exact dite_eq_left y.property
  change MemLp (interiorLaplace κ f ∘ (Subtype.val : Ω → X)) 2
    (μ.comap (Subtype.val : Ω → X)) ↔ _
  rw [he]

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame mX Z)
    {u : Lp ℝ 2 μ × Lp Z 2 μ} {f : Ω → ℝ}

include m in
omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
/-- For a smooth member of the Dirichlet space with square-integrable
Laplacian, the weak equation follows from Green's identity on compact tests. -/
theorem weakPoisson_of_laplace (hn : 1 ≤ n) (hr : Restriction kX κ)
    (hu : u ∈ dirichletGraph μ F.grad (Ω : Set X))
    (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (he : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, u.1 x = f ⟨x,hx⟩)
    (hΔ : MemLp (interiorLaplace κ f) 2 μ) :
    WeakPoisson (dirichletGraph μ F.grad Ω) (hΔ.toLp _) u := by
  have hrep : ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X), y.val ∈ Ω → u.1 y.val = f y := by
    filter_upwards [(ae_restrict_iff_subtype Ω.isOpen.measurableSet).mp
      (ae_restrict_of_ae he)] with y hy
    exact fun h => hy h
  refine (weak_poisson_iff_tests μ _ Ω.isOpen.measurableSet _ _).mpr ⟨hu,?_⟩
  intro t ht
  have h := test_laplace (mX := mX) m hn hr t (S := (Ω : Set X)) ht Subset.rfl
    (b := u.1) hf hrep
  rw [F.green_graph (Ω := Ω) hu t,← h,← integral_indicator Ω.isOpen.measurableSet]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hΔ.coeFn_toLp] with x hx
  by_cases hΩ : x ∈ Ω
  · rw [indicator_of_mem hΩ,hx,mul_comm]
  · have hz : t.val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hΩ (ht h))
    rw [indicator_of_notMem hΩ,hz,zero_mul]

end DivisorNeighborhoods.Trace.Tensor
