module

public import Bridges.TraceFramesV7
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The inverse metric in a real chart of Lemma 2.1

In the real axes of a unitary frame the metric of v7 is the usual
inner product. The gradients of the real coordinates are the dual
vectors. Their Gram matrix is the inverse metric in this chart.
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

variable {n r : ℕ}

theorem axes_metric (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) (v w : Tangent n) :
    Constant.B (omega b) (axes b v) (axes b w) = ⟪v,w⟫_ℝ := by
  let B := EuclideanSpace.basisFun (Fin n × Bool) ℝ
  have h (i : Fin n × Bool) :
      Constant.B (omega b) (axes b (B i)) (axes b w) = ⟪B i,w⟫_ℝ := by
    rw [← B.sum_repr w,map_sum,map_sum,inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,real_inner_smul_right,smul_eq_mul]
    rw [show axes b (B i) = _ from axes_apply b i,
      show axes b (B j) = _ from axes_apply b j,orthonormal_axes]
    rw [orthonormal_iff_ite.mp B.orthonormal]
  rw [← B.sum_repr v,map_sum,map_sum,sum_apply,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,real_inner_smul_left,h]

variable (A : Tangent n ≃L[ℝ] Box r)

/-- The vector dual to the differential of the ith coordinate. -/
def dual (i : Fin (r+1)) : Tangent n :=
  (InnerProductSpace.toDual ℝ (Tangent n)).symm
    ((ContinuousLinearMap.proj i).comp A.toContinuousLinearMap)

theorem dual_pair (i : Fin (r+1)) (v : Tangent n) :
    ⟪dual A i,v⟫_ℝ = A v i := by
  rw [← InnerProductSpace.toDual_apply_apply,dual,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem dual_independent : LinearIndependent ℝ (dual A) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  let e := Pi.basisFun ℝ (Fin (r+1))
  have h := congrArg (fun v => ⟪v,A.symm (e i)⟫_ℝ) hf
  simpa [sum_inner,real_inner_smul_left,dual_pair,e,Pi.basisFun_apply,Pi.single_apply] using h

theorem positive {ρ : ℝ} (hρ : 0 < ρ) :
    (Matrix.of fun i j => ρ * ⟪dual A i,dual A j⟫_ℝ).PosDef :=
  (Matrix.posDef_gram_of_linearIndependent (dual_independent A)).smul hρ

theorem expand (v : Tangent n) :
    ∑ i, A v i • A.symm (Pi.basisFun ℝ (Fin (r+1)) i) = v := by
  have h := congrArg A.symm ((Pi.basisFun ℝ (Fin (r+1))).sum_repr (A v))
  simpa only [map_sum,map_smul,Pi.basisFun_repr,ContinuousLinearEquiv.symm_apply_apply] using h

/-- Multiplication by the covariant matrix gives the density times the identity. -/
theorem inverse_metric (ρ : ℝ) :
    (Matrix.of fun i j => ρ * ⟪dual A i,dual A j⟫_ℝ) *
      (Matrix.of fun i j => ⟪A.symm (Pi.basisFun ℝ (Fin (r+1)) i),
        A.symm (Pi.basisFun ℝ (Fin (r+1)) j)⟫_ℝ) = ρ • (1 : Matrix (Fin (r+1)) _ ℝ) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [Matrix.of_apply,mul_assoc,← Finset.mul_sum]
  congr 1
  have ht := congrArg (fun v => ⟪v,A.symm (Pi.basisFun ℝ (Fin (r+1)) j)⟫_ℝ) (expand A (dual A i))
  rw [sum_inner,dual_pair,A.apply_symm_apply] at ht
  simp only [real_inner_smul_left] at ht
  have hd (l) : ⟪dual A i,dual A l⟫_ℝ = A (dual A i) l := by rw [real_inner_comm,dual_pair]
  simp only [hd]
  simpa [Pi.basisFun_apply,Pi.single_apply,eq_comm] using ht

end DivisorNeighborhoods.Trace.Divergence
