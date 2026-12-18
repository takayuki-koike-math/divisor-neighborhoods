module

public import Bridges.LeviKernel
public import Bridges.VolumeForm

/-!
# The complex normal and the tangential trace

Diagonalize du ∧ dᶜu, a rank-one form at a regular point. Its positive
eigendirection is the complex normal. All other basis vectors span
the kernel of ∂u.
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

structure NormalAxis (b : E ≃ₗ[ℂ] (ι → ℂ)) (g : E →L[ℝ] ℝ) where
  i : ι
  pos : 0 < (radial_real g).values b i
  zero : ∀ j, j ≠ i → (radial_real g).values b j = 0

namespace NormalAxis

theorem exists_axis (hn : 2 ≤ Fintype.card ι) (hg : g ≠ 0) :
    Nonempty (NormalAxis b g) := by
  let r := radial_real g
  have hp (j : ι) : 0 ≤ r.values b j :=
    r.values_nonneg b (by rw [radial_entry]; exact gradEntry_nonneg g) _
  obtain ⟨i,hi⟩ : ∃ i, 0 < r.values b i := by
    by_contra! h
    apply hg
    ext v
    have hz (j : ι) : r.values b j = 0 := le_antisymm (h j) (hp j)
    have he : gradEntry g v = 0 := by
      rw [← radial_entry,quadratic b r]
      simp [hz]
    exact ((grad_zero _).mp he).1
  refine ⟨⟨i,hi,?_⟩⟩
  intro j hj
  by_contra he
  have hpos := Growth.wedge_pos hp (Finset.one_lt_card.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,he⟩,
     i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi.ne'⟩,hj⟩)
  have ht := square_top b hn r
  have aux {R : Type} [Ring R] (v w : R) (h : v * v = 0) : v * (v * w) = 0 := by
    rw [← mul_assoc,h,zero_mul]
  have hz := aux (R := Total E) (put (radialForm g))
    (put (omega b) ^ (Fintype.card ι - 2)) (radial_square g)
  have hh : 0 < wFactor ι * Trace.wedgeCoefficient (r.values b) :=
    mul_pos (by unfold wFactor; positivity) hpos
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne') (volume_ne b)) (ht.symm.trans hz)

variable {b} (N : NormalAxis b g)

/-- The coframe with one distinguished normal index. -/
def adapted (b : E ≃ₗ[ℂ] (ι → ℂ)) (g : E →L[ℝ] ℝ) :=
  spectral b ((radial_real g).herm b)

include N in
theorem tangent_iff (v : E) :
    ComplexTangent g v ↔ adapted b g v N.i = 0 := by
  rw [← grad_zero,← radial_entry,quadratic b (radial_real g),
    Finset.sum_eq_single N.i]
  · rw [mul_eq_zero,or_iff_right N.pos.ne',sq_eq_zero_iff,norm_eq_zero]
    rfl
  · intro j _ hj
    rw [N.zero j hj,zero_mul]
  · simp

include N in
theorem tangent_span (v : E) (hv : ComplexTangent g v) :
    v = ∑ j ∈ Finset.univ.erase N.i, adapted b g v j • axis (adapted b g) j := by
  have he : ∑ j, adapted b g v j • axis (adapted b g) j = v := by
    apply (adapted b g).injective
    rw [map_sum]
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N.i),(N.tangent_iff v).mp hv,
    zero_smul,zero_add] at he
  exact he.symm

include N in
theorem tangent_axis {j : ι} (hj : j ≠ N.i) :
    ComplexTangent g (axis (adapted b g) j) := by
  rw [N.tangent_iff,axis_apply,Pi.single_eq_of_ne (Ne.symm hj)]

end NormalAxis
end DivisorNeighborhoods.Kahler.Boundary
