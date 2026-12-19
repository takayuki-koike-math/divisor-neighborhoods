module

public import Bridges.TraceCometricV7
public import Bridges.TraceOperatorSmoothV7
public import Bridges.TraceOperatorV7
public import Bridges.BoundaryAtlas

/-!
# The real coordinate gradients in the ambient metric

Use a pointwise unitary frame only for linear algebra. Near any chosen
point each real coordinate agrees with a compactly supported smooth
function, so its gradient can also be read by the exterior calculus.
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
open MetricFrame

open Kahler.Boundary

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    (k : Kahler.Background (H n) X) (l : I)

def chartAxes {y : Box r} (hy : y ∈ (c l).target) : Tangent n ≃L[ℝ] Box r :=
  (referenceAxes k ((c l).symm y)).trans (N.iso l hy).symm

def weight (y : Box r) := (topIn id c (volumeField k id n) l y).re

open Classical in
def matrix (i j : Fin (r+1)) (y : Box r) : ℝ :=
  if hy : y ∈ (c l).target then
    weight (c := c) k l y * ⟪dual (chartAxes N k l hy) i,dual (chartAxes N k l hy) j⟫_ℝ
  else 0

theorem matrix_eq (i j : Fin (r+1)) {y : Box r} (hy : y ∈ (c l).target) :
    matrix N k l i j y =
      weight (c := c) k l y * ⟪dual (chartAxes N k l hy) i,dual (chartAxes N k l hy) j⟫_ℝ :=
  dite_eq_left hy

theorem matrix_positive {y : Box r} (hy : y ∈ (c l).target)
    (hp : 0 < weight (c := c) k l y) :
    (Matrix.of fun i j => matrix N k l i j y).PosDef := by
  simp only [matrix_eq N k l _ _ hy]
  exact positive _ hp

/-- The covariant matrix here is exactly g(v,w) = ω(v,Jw), with the
real coordinate vectors transported into the centered complex chart. -/
theorem matrix_metric {y : Box r} (hy : y ∈ (c l).target) :
    let x := (c l).symm y
    let e := Pi.basisFun ℝ (Fin (r+1))
    (Matrix.of fun i j => matrix N k l i j y) *
      (Matrix.of fun i j => Constant.B (k.coeff x x) (N.iso l hy (e i)) (N.iso l hy (e j))) =
        weight (c := c) k l y • (1 : Matrix (Fin (r+1)) _ ℝ) := by
  intro x e
  let A := chartAxes N k l hy
  let b := k.frame (LinearEquiv.refl ℂ (H n)) x
  have he (i) : axes b (A.symm (e i)) = N.iso l hy (e i) :=
    (referenceAxes k x).apply_symm_apply _
  have hg (i j) : Constant.B (k.coeff x x) (N.iso l hy (e i)) (N.iso l hy (e j)) =
      ⟪A.symm (e i),A.symm (e j)⟫_ℝ := by
    rw [← he i,← he j,← k.frame_spec (LinearEquiv.refl ℂ (H n)) x]
    exact axes_metric b _ _
  simp only [matrix_eq N k l _ _ hy,hg]
  exact inverse_metric A _

theorem gradient_eq (v : smoothTests (H n) X) {y : Box r} (hy : y ∈ (c l).target) (w : Tangent n) :
    ⟪gradientField (initial k) v ((c l).symm y),w⟫_ℝ =
      fderiv ℝ (v.val ∘ (c l).symm) y (chartAxes N k l hy w) := by
  have hv : Regular (H n) (id : X → X) v.val := fun z => Coordinates.smooth_pull (v.val.contMDiff z)
  have hd : fderiv ℝ (v.val ∘ (c l).symm) y =
      (diff (H n) v.val ((c l).symm y)).comp (N.iso l hy).toContinuousLinearMap :=
    (scalar_in_chart N continuous_id hv l hy).2
  rw [← InnerProductSpace.toDual_apply_apply,gradientField,LinearIsometryEquiv.apply_symm_apply,hd]
  exact congrArg (diff (H n) v.val ((c l).symm y))
    ((N.iso l hy).apply_symm_apply (referenceAxes k ((c l).symm y) w)).symm

theorem gradient_expand (v : smoothTests (H n) X) {y : Box r} (hy : y ∈ (c l).target) :
    gradientField (initial k) v ((c l).symm y) =
      ∑ j, partialR j (v.val ∘ (c l).symm) y • dual (chartAxes N k l hy) j := by
  apply ext_inner_right ℝ
  intro w
  rw [gradient_eq N k l v hy,sum_inner]
  let A := chartAxes N k l hy
  let D := fderiv ℝ (v.val ∘ (c l).symm) y
  have h := congrArg D ((Pi.basisFun ℝ (Fin (r+1))).sum_repr (A w))
  rw [map_sum] at h
  simp only [Pi.basisFun_repr,map_smul,smul_eq_mul] at h
  refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [real_inner_smul_left,dual_pair,mul_comm]
  rfl

theorem row (i : Fin (r+1)) (v : smoothTests (H n) X) {y : Box r} (hy : y ∈ (c l).target) :
    ∑ j, matrix N k l i j y * partialR j (v.val ∘ (c l).symm) y =
      weight (c := c) k l y * ⟪dual (chartAxes N k l hy) i,
        gradientField (initial k) v ((c l).symm y)⟫_ℝ := by
  rw [gradient_expand N k l v hy,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right,matrix_eq N k l _ _ hy]
  ring

theorem coordinate_gradient (i : Fin (r+1)) (u : smoothTests (H n) X)
    {y : Box r} (hy : y ∈ (c l).target)
    (hu : u.val ∘ (c l).symm =ᶠ[𝓝 y] (fun z => z i)) :
    gradientField (initial k) u ((c l).symm y) = dual (chartAxes N k l hy) i := by
  apply ext_inner_right ℝ
  intro w
  let P : Box r →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : fderiv ℝ (u.val ∘ (c l).symm) y = P := hu.fderiv_eq.trans P.hasFDerivAt.fderiv
  rw [gradient_eq N k l u hy,dual_pair,he]
  rfl

variable [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X]

include N in
theorem coordinate_test (i : Fin (r+1)) {y : Box r} (hy : y ∈ (c l).target) :
    ∃ u : smoothTests (H n) X, u.val ∘ (c l).symm =ᶠ[𝓝 y] (fun z => z i) := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let e := c l
  let x := e.symm y
  obtain ⟨K,hK,hxK,hKe⟩ := exists_compact_subset e.open_source (e.map_target hy)
  obtain ⟨u,hu,hu',_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ,H n) (isClosed_singleton (x := x)) (singleton_subset_iff.mpr hxK)
  rw [nhdsSet_singleton] at hu
  let P : Box r →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f := fun z => u z * P (e z)
  have hz (z : X) (h : z ∉ K) : f z = 0 := by simp [f,hu' z h]
  have hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f := by
    intro z
    by_cases h : z ∈ K
    · have hc := (OnOpen.coord_smooth N l).contMDiffAt (e.open_source.mem_nhds (hKe h))
      exact (u.contMDiff z).mul ((P.contMDiff _).comp z hc)
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with a ha
      exact hz a ha
  have hk : HasCompactSupport f := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun z h => by_contra fun hh => h (hz z hh)) hK.isClosed
  refine ⟨⟨⟨f,hf⟩,hk⟩,?_⟩
  filter_upwards [(e.continuousAt_symm hy).eventually hu,e.open_target.eventually_mem hy] with z h hz'
  change u (e.symm z) * P (e (e.symm z)) = z i
  rw [h,e.right_inv hz',one_mul]
  rfl

end DivisorNeighborhoods.Trace.Divergence
