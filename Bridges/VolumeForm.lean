module

public import Bridges.TopDegree
public import Bridges.Pull
public import Mathlib.Tactic.LinearCombination

/-!
# Nonvanishing of the normalized Kähler volume

Evaluate on successive pairs (eᵢ, i eᵢ). The shuffle expansion reduces to
two terms at every step. The resulting top form takes the value one.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS.ScalarExteriorProduct Finset Complex
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

variable [FiniteDimensional ℝ E]

theorem cons_one (a : Piece E p) (d : Piece E 1) (v : E) (s : Fin p → E)
    (h : ∀ j, oneToLinear d (s j) = 0) :
    wedge a d (Fin.cons v s) = ((-1 : ℤ)^p) • (oneToLinear d v * a s) := by
  rw [wedge_one_apply,Fin.sum_univ_succ]
  simp [h]

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem remove_second (v w : E) (s : Fin p → E) :
    Fin.removeNth (α := fun _ => E) (0 : Fin (p+1)).succ (Fin.cons v (Fin.cons w s)) = Fin.cons v s := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Fin.removeNth]
  · simp [Fin.removeNth]

theorem cons_two (a : Piece E p) (r d : Piece E 1) (v w : E) (s : Fin p → E)
    (hr : ∀ j, oneToLinear r (s j) = 0) (hd : ∀ j, oneToLinear d (s j) = 0) :
    wedge (wedge a r) d (Fin.cons v (Fin.cons w s)) =
      (oneToLinear r v * oneToLinear d w - oneToLinear r w * oneToLinear d v) * a s := by
  rw [wedge_one_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.removeNth_zero,Fin.tail_cons,
    remove_second,hd,zero_mul,smul_zero,sum_const_zero,add_zero,
    cons_one a r w s hr,cons_one a r v s hr,Fin.val_zero,Fin.val_succ]
  simp only [← Int.cast_smul_eq_zsmul ℂ,smul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  have he : ((-1 : ℂ)^p)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [pow_succ]
  linear_combination (oneToLinear r v * oneToLinear d w - oneToLinear r w * oneToLinear d v) *
    a s * he

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

omit [Fintype ι] in
theorem axis_volume (i : ι) (a : Piece E p) (s : Fin p → E) (h : ∀ j, b (s j) i = 0) :
    wedge (wedge a (row b i)) (col b i) (Fin.cons (axis b i) (Fin.cons (I • axis b i) s)) =
      a s := by
  have hr (v : E) : oneToLinear (row b i) v = (I / 2) * b v i := rfl
  have hd (v : E) : oneToLinear (col b i) v = conj (b v i) := rfl
  rw [cons_two _ _ _ _ _ _ (by simp [hr,h]) (by simp [hd,h])]
  simp only [hr,hd,map_smul,axis_apply,Pi.single_eq_same,Pi.smul_apply,
    smul_eq_mul,mul_one,map_one,conj_I]
  ring_nf
  simp [I_sq]

/-- Factor out a remaining coframe pair even when the other rows and
columns have already been used. -/
theorem fill_volume (S : Finset ι) :
    ∃ (p : ℕ) (a : Piece E p) (s : Fin p → E), p = 2 * S.card ∧ a s = 1 ∧
      (∀ i ∉ S, ∀ j, b (s j) i = 0) ∧
      ∀ x : Total E, (∀ j ∉ S, x * (cells b).block j = 0) →
        x * divided (cells b).omega S.card = x * put a := by
  let : Ring (Total E) := inferInstance
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,scalar 1,Fin.elim0,by simp,rfl,fun _ _ j => j.elim0,fun x _ => ?_⟩
    simp [divided,put_scalar]
  | @insert i S hi ih =>
    obtain ⟨p,a,s,hp,ha,hs,hm⟩ := ih
    refine ⟨p+1+1,wedge (wedge a (row b i)) (col b i),
      Fin.cons (axis b i) (Fin.cons (I • axis b i) s),?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi]; omega
    · rw [axis_volume b i a s (hs i hi),ha]
    · intro j hj l
      obtain ⟨hne,hout⟩ := not_or.mp (show ¬ (j = i ∨ j ∈ S) from by simpa using hj)
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun r => ?_) k) l
      · simp [hne]
      · simp [hne]
      · simp [hs j hout]
    · intro x hx
      have ht := (cells b).blocks
      have hz : ∀ j ∉ S, x * (cells b).block i * (cells b).block j = 0 := by
        intro j hj
        by_cases he : j = i
        · subst j; rw [mul_assoc,ht.sq,mul_zero]
        · rw [mul_assoc,(ht.commute i j).eq,← mul_assoc,hx j (by simp [hj,he]),zero_mul]
      rw [card_insert_of_notMem hi,Cells.omega,
        ht.mark (card_insert_of_notMem hi) hx (mem_insert_self _ _)]
      rw [Cells.omega] at hm
      rw [hm _ hz]
      rw [← put_mul,← put_mul,mul_assoc x,show (cells b).block i = put (row b i) * put (col b i)
        from rfl,put_mul (row b i) (col b i),
        (two_commute (wedge (row b i) (col b i)) a).eq,← put_mul (row b i) (col b i),
        ← mul_assoc (put a)]

theorem volume_witness :
    ∃ (a : Piece E (2 * Fintype.card ι)) (s : Fin (2 * Fintype.card ι) → E),
      vol b = put a ∧ a s = 1 := by
  let : Ring (Total E) := inferInstance
  obtain ⟨p,a,s,hp,ha,_,hm⟩ := fill_volume b univ
  rw [card_univ] at hp
  subst p
  refine ⟨a,s,?_,ha⟩
  have he := hm 1 (by simp)
  rw [one_mul,one_mul,card_univ,← put_omega] at he
  exact he

theorem volume_ne : vol b ≠ 0 := by
  obtain ⟨a,s,ha,h⟩ := volume_witness b
  rw [ha]
  intro he
  have hz : a = 0 := put_injective (he.trans (map_zero _).symm)
  rw [hz] at h
  exact zero_ne_one h

end DivisorNeighborhoods.Kahler
