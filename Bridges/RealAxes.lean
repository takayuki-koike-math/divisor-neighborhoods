module

public import Bridges.ExteriorNorm
public import Bridges.Quadratic

/-!
# Checking the real frame and the norm in (2.2)

The real tangent vectors underlying a complex unitary frame, together
with their images under J, constitute an orthonormal real basis for
g(v,w) = ω(v,Jw). The exterior norm can thus also be read as the
ordinary sum over unordered pairs of the basis.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Complex Matrix ANNS.HermitianSignature
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    (b : E ≃ₗ[ℂ] (ι → ℂ))

def realAxes (i : ι × Bool) : E :=
  if i.2 then I • axis b i.1 else axis b i.1

theorem metric_pair (v w : E) :
    Constant.B (omega b) v w = (matrixForm 1 (b v) (b w)).re := by
  rw [Constant.B_apply,omega,form_apply b isHermitian_one, map_smul, matrixForm,
    star_smul, smul_dotProduct, Complex.star_def, Complex.conj_I, smul_eq_mul,
    neg_mul, Complex.neg_im,Complex.I_mul_im,neg_neg,ofReal_re]
  rfl

theorem orthonormal_axes (p q : ι × Bool) :
    Constant.B (omega b) (realAxes b p) (realAxes b q) = if p = q then 1 else 0 := by
  have h (i j : ι) : matrixForm 1 (b (axis b i)) (b (axis b j)) =
      if i = j then (1:ℂ) else 0 := by
    simp [matrixForm,Matrix.one_apply,eq_comm]
  rw [metric_pair]
  obtain ⟨i,s⟩ := p
  obtain ⟨j,t⟩ := q
  have h' := h i j
  rw [matrixForm,one_mulVec] at h'
  cases s <;> cases t <;>
    simp only [realAxes,Bool.false_eq_true,ite_false,ite_true,matrixForm,one_mulVec,
      map_smul,star_smul,smul_dotProduct,dotProduct_smul,h',smul_eq_mul,Complex.star_def,
      Complex.conj_I] <;> by_cases hij : i = j <;> simp [hij]

theorem axes_independent : LinearIndependent ℝ (realAxes b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf p
  have he := congrArg (Constant.B (omega b) (realAxes b p)) hf
  simpa [map_sum,orthonormal_axes] using he

variable [FiniteDimensional ℂ E]

theorem axes_span : Submodule.span ℝ (Set.range (realAxes b)) = ⊤ := by
  rcases isEmpty_or_nonempty ι with h|h
  · apply top_unique
    intro v _
    have hv : v = 0 := b.injective (Subsingleton.elim _ _)
    rw [hv]
    exact Submodule.zero_mem _
  apply (axes_independent b).span_eq_top_of_card_eq_finrank
  rw [Fintype.card_prod,Fintype.card_bool,← Module.finrank_mul_finrank ℝ ℂ E,
    Complex.finrank_real_complex,b.finrank_eq,Module.finrank_pi,Nat.mul_comm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E] in
theorem twoNormSq_real (a : Piece E 2) :
    twoNormSq b a =
      (∑ p, ∑ q, (a ![realAxes b p,realAxes b q]).re ^ 2) / 2 := by
  rw [twoNormSq,Fintype.sum_prod_type,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,Fintype.sum_bool,frameBlock]
  simp only [realAxes,Bool.false_eq_true,ite_false,ite_true]
  ring

end DivisorNeighborhoods.Kahler
