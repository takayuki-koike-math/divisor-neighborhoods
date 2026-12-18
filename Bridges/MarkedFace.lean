module

public import Bridges.FaceExterior

/-!
# From face evaluation to a top exterior coefficient

The coordinate defining the half-space has differential −du.
The inward normal coordinate contributes the minus sign in ANNS's
outward boundary integral.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Exterior OrientedAtlasIntegral
local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m n : ℕ} [TopologicalSpace X] [ChartedSpace (Box n) X]
    {c : A → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M} {u : M → ℝ} {t : ℝ}

open ANNS.ManifoldExteriorDerivative
variable {R : BoundaryDomainCharts c {x | u (p x) ≤ t}} {j : A} {i : Fin (n+1)} {y : Box n}

omit [ChartedSpace (Box n) X] [TopologicalSpace M] in
theorem marked_value (hm : Marked c (u ∘ p) t R) (hi : R.kind j = .boundary i)
    (hy : y ∈ (c j).target) : u (p ((c j).symm y)) = t - y i := by
  have he := hm j y hy
  rw [hi] at he
  change y i = t - u (p ((c j).symm y)) at he
  linarith

omit [FiniteDimensional ℝ E] in
theorem marked_differential (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hu : Regular E p u) (hm : Marked c (u ∘ p) t R) (hi : R.kind j = .boundary i)
    (hy : y ∈ (c j).target) (v : Box n) :
    diff E u (p ((c j).symm y)) ((U.frames C).tangent (c j) y v) = -v i := by
  let P : Box n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : u ∘ p ∘ (c j).symm =ᶠ[𝓝 y] ((fun _ => t) - ⇑P) :=
    ((c j).open_target.eventually_mem hy).mono fun _ hz => marked_value hm hi hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [(scalar_in_chart U hp hu j hy).2,
    ((hasFDerivAt_const (𝕜 := ℝ) t y).sub P.hasFDerivAt).fderiv,zero_sub] at hd
  rw [U.tangent C j hy]
  exact DFunLike.congr_fun hd v

theorem wedge_face (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hu : Regular E p u) (hm : Marked c (u ∘ p) t R) (hi : R.kind j = .boundary i)
    (hy : y ∈ (c j).target) (a : X → Total E) :
    face (c j) ((U.frames C).component n a) i y =
      (topIn p c (differential p u * a) j y).re := by
  let L := (U.frames C).tangent (c j) y
  let x := (c j).symm y
  let d := (first (diff E u (p x))).compContinuousLinearMap L
  have hd (v : Box n) : ScalarExteriorProduct.oneToLinear d v = -(v i : ℂ) := by
    change (diff E u (p x) (L v) : ℂ) = _
    exact (congrArg Complex.ofReal (marked_differential U C hp hu hm hi hy v)).trans
      (Complex.ofReal_neg _)
  rw [face,PointFrames.component_chart,Function.comp_apply,← U.coefficient_eq C _ j hy]
  change (-faceCoefficient n i (part n (pull L (a x)))).re =
    (part (n+1) (pull L (put (first (diff E u (p x))) * a x)) (frame n)).re
  rw [map_mul,pull_put]
  exact congrArg Complex.re (outward i d (pull L (a x)) hd).symm

end DivisorNeighborhoods.Kahler.Boundary
