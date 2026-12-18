module

public import Bridges.Geometric

/-!
# Rank without a choice of Kähler metric or eigenbasis

The real (1,1)-form determines a complex-linear map to the conjugate
dual. Its rank agrees with the rank of the ANNS matrix in every frame.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS.HermitianSignature Exterior
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E M X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [Fintype ι] (b : E ≃ₗ[ℂ] (ι → ℂ))
    {a : Piece E 2}

namespace Real11

def dim (ha : Real11 a) := Module.finrank ℂ (LinearMap.range ha.hermitian)

theorem matrix_rank (ha : Real11 a) : (ha.matrix b).rank = ha.dim := by
  let e := Module.Basis.ofEquivFun b
  let j : (E →ₗ⋆[ℂ] ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f i => f (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := fun _ _ he => e.ext (fun i => congrFun he i)
  have he : (ha.matrix b).mulVecLin.comp b.toLinearMap = j.comp ha.hermitian := by
    apply e.ext
    intro i
    classical
    have hb : b (e i) = Pi.single i 1 := by
      ext l
      rw [← Module.Basis.ofEquivFun_repr_apply]
      change e.repr (e i) l = _
      rw [Module.Basis.repr_self,Finsupp.single_apply,Pi.single_apply]
      simp [eq_comm]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe,hb,Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one]
    rfl
  have hh := congrArg LinearMap.range he
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr b.surjective),
    LinearMap.range_comp] at hh
  rw [← Matrix.finrank_range_mulVecLin,hh]
  exact (Submodule.equivMapOfInjective j hj ha.hermitian.range).symm.finrank_eq

include b in
theorem dim_le (ha : Real11 a) : ha.dim ≤ Fintype.card ι := by
  rw [← ha.matrix_rank b]
  exact Matrix.rank_le_card_height _

end Real11

variable [TopologicalSpace M] [ChartedSpace E M] {p : X → M} {Φ : M → ℝ} {z : M}

def SmoothAt.leviRank (h : SmoothAt E Φ z) := h.real.dim

variable [FiniteDimensional ℝ E] [DecidableEq ι]

theorem rank_affine (k : Background E M) (hΦ : Regular E p Φ)
    (c₀ : ℝ) (x : X) (hx : c₀ + 1 < Φ (p x)) :
    Growth.leviRank (spectrum k b hΦ c₀ x) = (hΦ x).leviRank :=
  (spectrum_rank k b hΦ c₀ x hx).trans ((hΦ x).real.matrix_rank _)

end DivisorNeighborhoods.Kahler
