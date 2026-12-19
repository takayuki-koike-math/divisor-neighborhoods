module

public import Bridges.TraceEllipticV7

/-!
# The energy density in unitary coordinates in Lemma 2.1

The complex structure interchanges the two real covectors in the top
degree product. The trace formula for a real (1,1)-form then applies to
the sum with its transpose.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ANNS.ScalarExteriorProduct
open Exterior Kahler Coefficients Complex
open scoped Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {n : ℕ} (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) (a c : H n →L[ℝ] ℝ)

private def cotPair := wedge (first a) (conjugateDiff c)

private theorem cotPair_apply (v w : H n) :
    cotPair a c ![v,w] =
      (((a w * c (I • v) - a v * c (I • w)) / (4 * Real.pi) : ℝ) : ℂ) := by
  rw [cotPair,wedge_one_one,conjugateDiff_apply,conjugateDiff_apply]
  change (a v : ℂ) * _ - (a w : ℂ) * _ = _
  push_cast
  ring

private theorem cotPair_swap (v w : H n) :
    cotPair a c ![I • v,I • w] = cotPair c a ![v,w] := by
  rw [cotPair_apply,cotPair_apply]
  simp only [smul_smul,I_mul_I,neg_one_smul,map_neg]
  congr 2
  ring

private theorem cotPair_real : Real11 (cotPair a c + cotPair c a) where
  real _ _ := by
    simp only [ContinuousAlternatingMap.add_apply,Complex.add_im,cotPair_apply,ofReal_im,add_zero]
  invariant v w := by
    simp only [ContinuousAlternatingMap.add_apply,cotPair_swap]
    exact add_comm _ _

private theorem omega_real : Real11 (omega b) where
  real _ _ := by rw [omega,form_apply b Matrix.isHermitian_one,ofReal_im]
  invariant v w := by
    rw [omega,form_apply b Matrix.isHermitian_one,form_apply b Matrix.isHermitian_one,
      map_smul,map_smul,ANNS.HermitianSignature.matrixForm,ANNS.HermitianSignature.matrixForm,
      Matrix.one_mulVec,Matrix.one_mulVec,star_smul,smul_dotProduct,dotProduct_smul,
      Complex.star_def,Complex.conj_I,smul_eq_mul,smul_eq_mul,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

private theorem power_piece (k : ℕ) :
    ∃ u : Piece (H n) (2*k), put (omega b) ^ k = put u := by
  induction k with
  | zero => exact ⟨scalar 1,by simp [put_scalar]⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    rw [Nat.mul_succ,pow_succ,hu,put_mul]
    exact ⟨_,rfl⟩

private theorem cotPair_part (hn : 1 ≤ n) :
    put (part (2*n) (put (cotPair a c) * put (omega b) ^ (n-1))) =
      put (cotPair a c) * put (omega b) ^ (n-1) := by
  obtain ⟨u,hu⟩ := power_piece b (n-1)
  rw [hu,put_mul,show 2*n = 2 + 2*(n-1) by omega,part_put]

private theorem cotPair_symmetric (hn : 1 ≤ n) :
    put (cotPair a c) * put (omega b) ^ (n-1) = put (cotPair c a) * put (omega b) ^ (n-1) := by
  have hd : Module.finrank ℝ (H n) = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (H n),Complex.finrank_real_complex,
      b.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  have hp : (cotPair a c).compContinuousLinearMap (Connection.J (H n)) = cotPair c a := by
    apply ext₂
    intro v w
    have he : Connection.J (H n) ∘ ![v,w] = ![I • v,I • w] := by funext i; fin_cases i <;> rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,he,cotPair_swap]
  have he := top_J b (Module.finBasisOfFinrankEq ℝ (H n) hd)
    (by rw [Fintype.card_fin]) (omega_real b) (put (cotPair a c) * put (omega b) ^ (n-1))
  rw [map_mul,map_pow,pull_put,pull_put,hp,(omega_real b).pull_J] at he
  rw [← cotPair_part b a c hn,← cotPair_part b c a hn,he]

/-- Read the real mixed energy density against the normalized Kähler volume. -/
theorem cotangent_top (hn : 1 ≤ n) (top : Total (H n) →ₗ[ℂ] ℂ) (h : top (vol b) = 1) :
    4 * Real.pi / (n-1).factorial *
      (top (put (first a) * (put (conjugateDiff c) * put (omega b) ^ (n-1)))).re =
      ∑ i : Fin n, (a (axis b i)*c (axis b i) + a (I • axis b i)*c (I • axis b i)) := by
  have ht := trace_top b (by simpa using hn) (cotPair_real a c)
  have hadd {A : Type} [Ring A] (u v w : A) : (u+v)*w = u*w+v*w := add_mul u v w
  simp only [zFactor,Fintype.card_fin,map_add] at ht
  rw [hadd (A := Total (H n)),cotPair_symmetric b a c hn] at ht
  have hs : (∑ i, thetaEntry (cotPair a c + cotPair c a) (axis b i)) =
      2 / (4 * Real.pi) * ∑ i : Fin n,
        (a (axis b i)*c (axis b i) + a (I • axis b i)*c (I • axis b i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [thetaEntry,ContinuousAlternatingMap.add_apply,Complex.add_re,cotPair_apply,
      Complex.ofReal_re,smul_smul,I_mul_I,neg_one_smul,map_neg]
    ring
  rw [hs] at ht
  have hv := congrArg (fun v => (top v).re) ht
  simp only [map_add,map_smul,h,smul_eq_mul,mul_one,Complex.add_re,ofReal_re] at hv
  rw [← mul_assoc (put (first a)),put_mul]
  change 4 * Real.pi / (n-1).factorial *
    (top (put (cotPair a c) * put (omega b) ^ (n-1))).re = _
  rw [cotPair_symmetric b a c hn]
  have hπ := Real.pi_ne_zero
  have hf : ((n-1).factorial : ℝ) ≠ 0 := by positivity
  field_simp at hv ⊢
  linarith

end DivisorNeighborhoods.Trace
