module

public import Bridges.NormalAxis

/-!
# The pointwise DNFS identity in the proof of Corollary 4.3

The coefficient relative to ωⁿ/n! is (n−2)! times the sole positive
eigenvalue of du ∧ dᶜu times the trace of ddᶜu on the complex tangent.
No simultaneous diagonalization is used.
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

open ANNS.HermitianSignature Exterior Coefficients
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (b : E ≃ₗ[ℂ] (ι → ℂ)) {a : Piece E 2} {g : E →L[ℝ] ℝ}

namespace NormalAxis
variable {b} (N : NormalAxis b g)

def tangentTrace (a : Piece E 2) :=
  ∑ j ∈ Finset.univ.erase N.i, thetaEntry a (axis (adapted b g) j)

def factor := wFactor ι * (radial_real g).values b N.i

theorem factor_pos : 0 < N.factor :=
  mul_pos (by unfold wFactor; positivity) N.pos

theorem trace_nonneg (hp : ∀ v, 0 ≤ thetaEntry a v) : 0 ≤ N.tangentTrace a :=
  Finset.sum_nonneg fun _ _ => hp _

theorem pair_trace :
    pair ((radial_real g).values b) (thetaEntry a ∘ axis (adapted b g)) =
      (radial_real g).values b N.i * N.tangentTrace a := by
  rw [pair,Finset.sum_eq_single N.i]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N.i),ite_eq_left rfl,zero_add,
      tangentTrace,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)
  · intro j _ hj
    simp [N.zero j hj]
  · simp

theorem trace_identity (hn : 2 ≤ Fintype.card ι) (ha : Real11 a) :
    put (radialForm g) * (put a * put (omega b) ^ (Fintype.card ι - 2)) =
      ((N.factor * N.tangentTrace a : ℝ) : ℂ) • vol b := by
  have he := mixed_top b hn (radial_real g) ha
  change put a * (put (radialForm g) * _) =
    ((wFactor ι * pair ((radial_real g).values b) (thetaEntry a ∘ axis (adapted b g)) : ℝ) : ℂ) • _ at he
  rw [N.pair_trace,← mul_assoc (wFactor ι)] at he
  have hm {R : Type} [Ring R] (x y z : R) (hc : Commute x y) :
      x * (y * z) = y * (x * z) := by rw [← mul_assoc,hc.eq,mul_assoc]
  exact (hm (R := Total E) (put (radialForm g)) (put a)
    (put (omega b) ^ (Fintype.card ι - 2)) (two_commute _ _)).trans he

theorem trace_null (ha : Real11 a) (hp : ∀ v, 0 ≤ thetaEntry a v)
    (hz : N.tangentTrace a = 0) (v : E) (hv : ComplexTangent g v) (w : E) :
    a ![v,w] = 0 := by
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp (axis (adapted b g) j))).mp hz
  apply ha.null_vector
  rw [N.tangent_span v hv,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [map_smul,null_of_diagonal b ha hp (he j hj),smul_zero]

end NormalAxis
end DivisorNeighborhoods.Kahler.Boundary
