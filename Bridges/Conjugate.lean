module

public import Bridges.AtlasDifferential
public import Bridges.ChartLevi
public import Bridges.Transform

/-!
# The conjugate differential on the punctured domain

For J acting by precomposition on every argument,
4π J(dᶜ a) = d(Ja). This identity also gives the compactly supported
primitive for Stokes in the top degree.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Forms ANNS ANNS.ChartTangentMaps Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] [ChartedSpace (BoxFormStokes.Model n) X]
    {c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)}
    (C : OrientedAtlasIntegral.OrientedCover c)

open Connection Complex
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def scale : ℂ := (↑(4 * Real.pi : ℝ) : ℂ)
theorem scale_ne : scale ≠ 0 := by
  unfold scale
  exact Complex.ofReal_ne_zero.mpr (by positivity)

def turn (X E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    (X → Total E) →ₐ[ℂ] (X → Total E) where
  toFun a x := pull (J E) (a x)
  map_zero' := funext fun _ => map_zero (pull (J E))
  map_one' := funext fun _ => map_one (pull (J E))
  map_add' a b := funext fun x => map_add (pull (J E)) (a x) (b x)
  map_mul' a b := funext fun x => map_mul (pull (J E)) (a x) (b x)
  commutes' z := funext fun _ => (pull (J E)).commutes z

section
omit [TopologicalSpace X]

theorem turn_turn (a : X → Total E) : turn X E (turn X E a) = grade X E a := by
  funext x
  change pull (J E) (pull (J E) (a x)) = sign E (a x)
  rw [pull_comp,sign]
  have he : (J E).comp (J E) = -(ContinuousLinearMap.id ℝ E) := by
    ext v
    change I • I • v = -v
    rw [smul_smul,I_mul_I,neg_one_smul]
  rw [he]

theorem turn_grade (a : X → Total E) : turn X E (grade X E a) = grade X E (turn X E a) :=
  funext fun _ => (sign_pull _ _).symm

theorem turn_inj : Function.Injective (turn X E) := by
  intro a b h
  have he := congrArg (turn X E) h
  rw [turn_turn,turn_turn] at he
  exact Function.Involutive.injective grade_invol he

end

namespace PointFrames
variable (L : PointFrames n X E)

def pair (L : PointFrames n X E) (C : OrientedAtlasIntegral.OrientedCover c) :
    Forms.Pair (X → Total E) :=
  (L.rule C).operators grade_invol (turn X E) turn_inj turn_grade scale scale_ne

omit [TopologicalSpace X] in
theorem turn_zero {a : X → Total E} {x : X} :
    turn X E a x = 0 ↔ a x = 0 := by
  change pull (J E) (a x) = 0 ↔ a x = 0
  apply map_eq_zero_iff _ _
  apply pull_injective _ (-(J E))
  ext v
  change I • -(I • v) = v
  rw [smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg]

theorem support_turn (a : X → Total E) : support (turn X E a) = support a := by
  unfold support
  simp only [ne_eq,turn_zero]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem support_scale (a : X → Total E) {z : ℂ} (hz : z ≠ 0) : support (z • a) = support a := by
  unfold support
  simp only [Pi.smul_apply,ne_eq,smul_eq_zero,hz,false_or]

theorem support_conjugate {a b : X → Total E} (h : (L.pair C).c.graph a b) :
    support b ⊆ support a := by
  have he := L.support_derivative C
    (show L.Derivative c (turn X E a) (scale • turn X E b) from h)
  rwa [support_scale _ scale_ne,support_turn,support_turn] at he

end PointFrames
end DivisorNeighborhoods.Kahler
