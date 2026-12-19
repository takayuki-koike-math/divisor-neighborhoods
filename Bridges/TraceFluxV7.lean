module

public import Bridges.TraceCoordinateGradientV7
public import Bridges.FaceExterior

/-!
# The divergence of a form of degree 2n − 1 in a real chart

ANNS expands the top exterior derivative as the sum of the derivatives
of the signed face coefficients. Wedging with a coordinate differential
reads the same coefficient. The sign here is that of dxᵢ itself.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Divergence
open Set Filter Kahler Exterior MeasureTheory
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

local notation "Box" => ANNS.BoxFormStokes.Model

open Kahler.Boundary ANNS.BoxFormStokes
open ANNS.ManifoldExteriorDerivative

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    (k : Kahler.Background (H n) X) (l : I)
variable [ChartedSpace (Box r) X] (C : OrientedCover c)
    (hd : 2 * Fintype.card (Fin n) = r+1)

local notation "coframe" => coframes k (LinearEquiv.refl ℂ (H n)) (id : X → X)
local notation "L" => (N.frames C)

variable {a t : X → Total (H n)}

def fluxForm (a : X → Total (H n)) (y : Box r) : ANNS.BoxFormStokes.Form r :=
  part r ((L).coord (c l) a y)

def readFace (i : Fin (r+1)) : ANNS.BoxFormStokes.Form r →L[ℝ] ℝ :=
  Complex.reCLM.comp ((faceCoefficient r i).restrictScalars ℝ)

def flux (a : X → Total (H n)) (i : Fin (r+1)) : Box r → ℝ :=
  readFace i ∘ fluxForm N l C a

theorem component_smooth (ha : (L).Derivative c a t) :
    ContDiffOn ℝ ∞ (fluxForm N l C a) (c l).target := by
  have h := (L).smooth_part ha r l
  rw [PointFrames.component_chart] at h
  exact h

theorem flux_smooth (ha : (L).Derivative c a t) (i : Fin (r+1)) :
    ContDiffOn ℝ ∞ (flux N l C a i) (c l).target :=
  (readFace i).contDiff.comp_contDiffOn (component_smooth N l C ha)

include hd in
theorem top_real (b : X → Total (H n)) {y : Box r} (hy : y ∈ (c l).target) :
    ((L).coefficient c b l y).re =
      weight (c := c) k l y * ((L).top coframe ((c l).symm y) (b ((c l).symm y))).re := by
  have hr := (L).reference_real C coframe hd l hy
  rw [(L).coord_spec C coframe hd l hy,Complex.mul_re,hr,mul_zero,sub_zero,
    reference_eq,Fintype.card_fin,N.coefficient_eq C _ l hy,mul_comm]
  rfl

private theorem wedge_coord (i : Fin (r+1)) (d : Piece (Box r) 1) (b : Total (Box r))
    (h : ∀ v, ANNS.ScalarExteriorProduct.oneToLinear d v = (v i : ℂ)) :
    part (r+1) (put d * b) (frame r) = faceCoefficient r i (part r b) := by
  rw [first_part,Finset.sum_eq_single i]
  · rw [h]
    change ((-1 : ℤ)^i.val) • (((frame r i i) : ℂ) * _) =
      ((-1 : ℤ)^i.val) • (part r b (i.removeNth (frame r)))
    simp [frame]
  · intro j _ hj
    rw [h,frame,Pi.single_eq_of_ne (Ne.symm hj)]
    simp
  · simp

include hd in
theorem flux_pair (a : X → Total (H n)) (i : Fin (r+1))
    (u : smoothTests (H n) X) {y : Box r} (hy : y ∈ (c l).target)
    (hu : u.val ∘ (c l).symm =ᶠ[𝓝 y] (fun z => z i)) :
    let x := (c l).symm y
    flux N l C a i y = weight (c := c) k l y *
      ((L).top coframe x (put (first (diff (H n) u.val x)) * a x)).re := by
  intro x
  let T := (L).tangent (c l) y
  let d := (first (diff (H n) u.val x)).compContinuousLinearMap T
  have hreg : Regular (H n) (id : X → X) u.val := fun p => Coordinates.smooth_pull (u.val.contMDiff p)
  have hder : fderiv ℝ (u.val ∘ (c l).symm) y = (diff (H n) u.val x).comp T := by
    unfold T
    rw [N.tangent C l hy]
    exact (scalar_in_chart N continuous_id hreg l hy).2
  let P : Box r →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp : (diff (H n) u.val x).comp T = P :=
    hder.symm.trans (hu.fderiv_eq.trans P.hasFDerivAt.fderiv)
  have h (v) : ANNS.ScalarExteriorProduct.oneToLinear d v = (v i : ℂ) :=
    congrArg Complex.ofReal (DFunLike.congr_fun hp v)
  refine Eq.trans ?_ (top_real N k l C hd (differential (E := H n) id u.val * a) hy)
  change (faceCoefficient r i (part r (pull T (a x)))).re =
    (part (r+1) (pull T (put (first (diff (H n) u.val x)) * a x)) (frame r)).re
  rw [map_mul,pull_put]
  exact congrArg Complex.re (wedge_coord i d (pull T (a x)) h).symm

include hd in
theorem flux_divergence (ha : (L).Derivative c a t) {y : Box r} (hy : y ∈ (c l).target) :
    ∑ i, partialR i (flux N l C a i) y =
      weight (c := c) k l y * ((L).top coframe ((c l).symm y) (t ((c l).symm y))).re := by
  have he : extDeriv (fluxForm N l C a) y (frame r) = (L).coefficient c t l y := by
    change extDeriv (part r ∘ (L).coord (c l) a) y (frame r) =
      part (r+1) ((L).coord (c l) t y) (frame r)
    rw [(ha l y hy).degree]
  have hs := ((component_smooth N l C ha).contDiffAt
    ((c l).open_target.mem_nhds hy)).differentiableAt (by simp)
  rw [← top_real N k l C hd t hy,← he,extDeriv_coefficient,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : Pi.basisFun ℝ (Fin (r+1)) i = frame r i := by
    simp [Pi.basisFun_apply,frame]
  rw [partialR,flux,fderiv_comp y (readFace i).differentiableAt hs,ContinuousLinearMap.fderiv,hb]
  rfl

end DivisorNeighborhoods.Trace.Divergence
