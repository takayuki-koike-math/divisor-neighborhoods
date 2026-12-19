module

public import Bridges.TraceDirichletGradientV7
public import Bridges.TraceBoundaryFormsV7

/-!
# The gradient error in the last integral of Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

open Coefficients Forms

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame m Z)
    [FiniteDimensional ℝ Z] {Ω : TopologicalSpace.Opens X}
    (s : SteinCover n Ω) (hF : ∀ x, Function.Bijective (F.frame x))

def errorFormAt (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))
    (u φ : X → ℝ) : m.B :=
  m.D.d (m.lift u) * (m.D.dc (m.lift u) * (m.D.ddc (m.lift φ) * m.Ω ^ (n-2)))

variable (hm : ∀ j, AEStronglyMeasurable (F.errorOp s hF j) μ)
    (hb : ∀ j, ∃ L, ∀ x, ‖F.errorOp s hF j x‖ ≤ L)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem error_coefficient (j : s.ι) (u : smoothTests (H n) X) {x : X} (hx : x ∈ Ω) :
    ⟪((F.errors s hF hm hb).field j).op x (gradientField F.frame u x),
        gradientField F.frame u x⟫_ℝ =
    m.coeff (errorFormAt m u.val (s.weights.φ j)) x / (n-2).factorial := by
  have hr : Regular (H n) (id : X → X) u.val := fun x => Coordinates.smooth_pull (u.val.contMDiff x)
  have hφ : Regular (H n) (id : X → X) (s.weights.φ j) :=
    fun x => Coordinates.smooth_pull (s.weights.smooth j x)
  change ⟪weightOperator s (fun y => F.errorCoeff hF y.val) j x (gradientField F.frame u x),
    gradientField F.frame u x⟫_ℝ = _
  rw [weightOperator,dite_eq_left hx]
  rw [F.errorCoeff_gradient hF,errorFormAt,Kahler.Model.coeff,map_mul (m.ev x),
    map_mul (m.ev x),map_mul (m.ev x),map_pow,m.d hr,m.dc hr,m.ddc hφ]
  rfl

/-- The continuous error form evaluated on the finite Dirichlet
solution is the integral of duₖ ∧ dᶜuₖ ∧ ddᶜφⱼ ∧ Bω over Uₖ. -/
theorem error_integral (j : s.ι) {S : Set X}
    (ho : IsOpen S) (hk : IsCompact (closure S)) (hi : S ⊆ Ω)
    {b : Lp ℝ 2 μ} {v : localGradients F.grad ((Ω : Set X) ∩ (s.V j : Set X))}
    (h : (b,v.val) ∈ dirichletGraph μ F.grad S)
    (u : smoothTests (H n) X) (he : ∀ᵐ x ∂μ, x ∈ S → b x = u.val x) :
    (F.errors s hF hm hb).form F.grad j v v =
      bulk m hk (errorFormAt m u.val (s.weights.φ j)) := by
  rw [ErrorPairing.form_eq,ErrorPairing.integral,bulk_apply,← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards [gradient_interior F ho h u he,gradient_exterior F ho h] with x h₁ h₂
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,h₁ hx]
    exact error_coefficient F s hF hm hb j u (hi hx)
  · rw [indicator_of_notMem hx,h₂ hx,inner_zero_right]

end DivisorNeighborhoods.Trace.Tensor
