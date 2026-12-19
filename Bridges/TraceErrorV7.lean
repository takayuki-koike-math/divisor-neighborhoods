module

public import Bridges.TraceEnergyV7

/-!
# The pointwise error coefficient in the last integral of Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler Exterior MeasureTheory ANNS.ChapterIII ComplexTangent
open scoped Topology InnerProductSpace Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {Ω : TopologicalSpace.Opens X} (s : SteinCover n Ω)


variable [IsFiniteMeasureOnCompacts μ] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    (F : MetricFrame m Z)


namespace MetricFrame

variable (hF : ∀ x, Function.Bijective (F.frame x))

def coordinates (x : X) : Z ≃L[ℝ] H n :=
  ContinuousLinearEquiv.ofBijective (F.frame x)
    (LinearMap.ker_eq_bot.mpr (hF x).1) (LinearMap.range_eq_top.mpr (hF x).2)

/-- Recover a cotangent vector from the given components of the gradient. -/
def covector (x : X) : Z →ₗ[ℝ] (H n →L[ℝ] ℝ) where
  toFun z := (InnerProductSpace.toDual ℝ Z z).comp (F.coordinates hF x).symm.toContinuousLinearMap
  map_add' a b := by rw [map_add,ContinuousLinearMap.add_comp]
  map_smul' r a := by simp only [map_smul,ContinuousLinearMap.smul_comp,RingHom.id_apply]

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem covector_gradient (x : X) (v : smoothTests (H n) X) :
    F.covector hF x (gradientField F.frame v x) = diff (H n) v.val x := by
  change (InnerProductSpace.toDual ℝ Z ((InnerProductSpace.toDual ℝ Z).symm _)).comp _ = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext w
  exact congrArg (diff (H n) v.val x) ((F.coordinates hF x).apply_symm_apply w)

private theorem first_add (a b : H n →L[ℝ] ℝ) : first (a+b) = first a + first b := by
  rw [first,ContinuousLinearMap.comp_add,map_add]
  rfl

private theorem add_left {A : Type} [Ring A] (a b c : A) : (a+b)*c = a*c+b*c := add_mul a b c
private theorem add_right {A : Type} [Ring A] (a b c : A) : a*(b+c) = a*b+a*c := mul_add a b c
private theorem scale_left {A : Type} [Ring A] [Algebra ℂ A] (r : ℂ) (a b : A) :
    (r • a)*b = r • (a*b) := smul_mul_assoc r a b
private theorem scale_right {A : Type} [Ring A] [Algebra ℂ A] (r : ℂ) (a b : A) :
    a*(r • b) = r • (a*b) := mul_smul_comm r a b

/-- In the ANNS exterior algebra, take the coefficient of
dv ∧ dᶜw ∧ α ∧ ω^(n−2)/(n−2)! relative to dVω. -/
def errorDensity (x : X) (α : Piece (H n) 2) (v w : Z) : ℝ :=
  (m.top x (put (first (F.covector hF x v)) *
    (put (conjugateDiff (F.covector hF x w)) *
      (put α * (m.ev x m.Ω) ^ (n-2))))).re / (n-2).factorial

def densityLinear (x : X) (α : Piece (H n) 2) : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (F.errorDensity hF x α)
    (by
      intro u v w
      rw [errorDensity,errorDensity,errorDensity,map_add,first_add,map_add,add_left (A := Total (H n)),map_add,
        Complex.add_re,add_div])
    (by
      intro r u w
      rw [errorDensity,errorDensity,map_smul,first_smul,map_smul,scale_left (A := Total (H n)),map_smul]
      simp [Complex.mul_re,mul_div_assoc])
    (by
      intro u v w
      rw [errorDensity,errorDensity,errorDensity,map_add,map_add,map_add,add_left (A := Total (H n)),add_right (A := Total (H n)),
        map_add,Complex.add_re,add_div])
    (by
      intro r u w
      rw [errorDensity,errorDensity,map_smul,dc_smul,map_smul,scale_left (A := Total (H n)),
        scale_right (A := Total (H n)),map_smul]
      simp [Complex.mul_re,mul_div_assoc])

variable [FiniteDimensional ℝ Z]

def densityOp (x : X) (α : Piece (H n) 2) : Z →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap
    ((InnerProductSpace.toDual ℝ Z).symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (F.densityLinear hF x α)))

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem densityOp_apply (x : X) (α : Piece (H n) 2) (v w : Z) :
    ⟪F.densityOp hF x α v,w⟫_ℝ = F.errorDensity hF x α v w :=
  congrArg (fun a : Z →L[ℝ] ℝ => a w)
    ((InnerProductSpace.toDual ℝ Z).apply_symm_apply
      (LinearMap.toContinuousLinearMap (F.densityLinear hF x α v)))

/-- The linear dependence on α is what allows the error terms in
Lemma 2.2 to be summed before integration. -/
def errorCoeff (x : X) : Piece (H n) 2 →ₗ[ℝ] (Z →L[ℝ] Z) where
  toFun := F.densityOp hF x
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    rw [add_apply,inner_add_left,densityOp_apply,densityOp_apply,
      densityOp_apply,errorDensity,errorDensity,errorDensity,map_add,add_left (A := Total (H n)),
      add_right (A := Total (H n)),add_right (A := Total (H n)),map_add,Complex.add_re,add_div]
  map_smul' r a := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    rw [RingHom.id_apply,smul_apply,real_inner_smul_left,densityOp_apply,
      densityOp_apply,errorDensity,errorDensity,
      ← IsScalarTower.algebraMap_smul ℂ r a,show (algebraMap ℝ ℂ) r = (r : ℂ) from rfl,map_smul,
      scale_left (A := Total (H n)),scale_right (A := Total (H n)),
      scale_right (A := Total (H n)),map_smul]
    simp [Complex.mul_re,mul_div_assoc]

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem errorCoeff_gradient (x : X) (α : Piece (H n) 2) (v w : smoothTests (H n) X) :
    ⟪F.errorCoeff hF x α (gradientField F.frame v x),gradientField F.frame w x⟫_ℝ =
      (m.top x (put (first (diff (H n) v.val x)) * (put (conjugateDiff (diff (H n) w.val x)) *
        (put α * (m.ev x m.Ω) ^ (n-2))))).re / (n-2).factorial := by
  rw [show F.errorCoeff hF x α = F.densityOp hF x α from rfl,densityOp_apply,errorDensity,
    covector_gradient,covector_gradient]

def errorOp (j : s.ι) :=
  weightOperator s (fun x => F.errorCoeff hF x.val) j

/-- Only measurability and a pointwise bound for the finitely many
coefficient fields are needed in the chosen frame. -/
def errors (hm : ∀ j, AEStronglyMeasurable (F.errorOp s hF j) μ)
    (hb : ∀ j, ∃ L, ∀ x, ‖F.errorOp s hF j x‖ ≤ L) : ErrorPairing s μ Z :=
  ⟨fun x => F.errorCoeff hF x.val,hm,hb⟩

end MetricFrame
end DivisorNeighborhoods.Trace
