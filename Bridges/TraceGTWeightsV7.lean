module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Reflection coefficients matching all normal derivatives

Interpolate evaluation at one using successively more negative nodes.
A new node sufficiently far to the left changes each old weight and
each lower absolute moment by less than a geometric error. The next
absolute moment bounds the tail when passing to the limit.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Filter Finset Polynomial
open scoped Topology

namespace Reflection

private def weight (n : ℕ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ (range (n+1)).erase k, (1 + b j) / (b j - b k)

private def mass (n : ℕ) (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), |weight n b k| * b k ^ m

private def extend (n : ℕ) (b : ℕ → ℝ) (t : ℝ) : ℕ → ℝ :=
  Function.update b (n+1) t

private theorem extend_prev {n k : ℕ} (hk : k < n+1) (b : ℕ → ℝ) (t : ℝ) :
    extend n b t k = b k := Function.update_of_ne hk.ne _ _

private theorem extend_last (n : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    extend n b t (n+1) = t := Function.update_self _ _ _

private theorem exact_moment (b : ℕ → ℝ) (hb : StrictMono b) (n m : ℕ) (hm : m ≤ n) :
    ∑ k ∈ range (n+1), weight n b k * (-b k)^m = 1 := by
  have hi : Set.InjOn (fun k => -b k) (range (n+1) : Set ℕ) :=
    fun _ _ _ _ h => hb.injective (neg_injective h)
  have hd : (X ^ m : ℝ[X]).degree < ↑(range (n+1)).card := by
    rw [degree_X_pow,card_range,Nat.cast_lt]
    exact Nat.lt_succ_of_le hm
  have he := congrArg (eval (1:ℝ)) (Lagrange.eq_interpolate hi hd)
  simp only [eval_pow,eval_X,one_pow,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,
    Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_sub,sub_neg_eq_add] at he
  rw [he]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  refine congrArg (fun x => (-b k)^m * x) (prod_congr rfl fun j _ => ?_)
  rw [show -b k + b j = b j - b k by ring,div_eq_mul_inv,mul_comm]

private theorem old_factor (c : ℝ) :
    Tendsto (fun t : ℝ => (1+t)/(t-c)) atTop (𝓝 1) := by
  have hf (a : ℝ) : Tendsto (fun t : ℝ => a/t) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have h := ((hf 1).add_const 1).div (tendsto_const_nhds.sub (hf c))
    (show (1:ℝ) - 0 ≠ 0 by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [← div_div_div_cancel_right₀ ht.ne' (1+t) (t-c),add_div,sub_div,div_self ht.ne',one_div]
  rfl

private theorem old_weight (b : ℕ → ℝ) {n k : ℕ} (hk : k ∈ range (n+1)) :
    Tendsto (fun t => weight (n+1) (extend n b t) k) atTop (𝓝 (weight n b k)) := by
  have ho := (old_factor (b k)).mul_const (weight n b k)
  rw [one_mul] at ho
  refine ho.congr' (Eventually.of_forall fun t => ?_)
  have h := mem_range.mp hk
  dsimp only
  unfold weight
  rw [range_add_one (n := n+1),erase_insert_of_ne h.ne',
    prod_insert (by simp),extend_last,extend_prev h]
  refine congrArg (fun x => (1+t)/(t-b k) * x) (prod_congr rfl fun j hj => ?_)
  rw [extend_prev (mem_range.mp (mem_erase.mp hj).2)]

private theorem new_factor (c : ℝ) :
    Tendsto (fun t : ℝ => (1+c)/(c-t) * t) atTop (𝓝 ((1+c)/(0-1))) := by
  have hf : Tendsto (fun t : ℝ => c/t) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have h := tendsto_const_nhds.div (hf.sub_const 1) (show (0:ℝ) - 1 ≠ 0 by norm_num)
    (a := 1+c)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (1+c)/(c/t-1) = _
  rw [show c/t-1 = (c-t)/t by rw [sub_div,div_self ht.ne'],div_div_eq_mul_div]
  ring

-- Of the n+1 factors in the new weight, n absorb one power
-- of the displacement each. The last factor still tends to zero.
private theorem new_weight (b : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun t => weight (n+1) (extend n b t) (n+1) * t^n) atTop (𝓝 0) := by
  have hf := tendsto_finsetProd (range n) (fun j _ => new_factor (b j))
  have hg := (new_factor (b n)).mul (tendsto_id.const_div_atTop (1:ℝ))
  rw [mul_zero] at hg
  have h := hf.mul hg
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have he : weight (n+1) (extend n b t) (n+1) =
      ∏ j ∈ range (n+1), (1+b j)/(b j-t) := by
    rw [weight,range_add_one,erase_insert_eq_erase,erase_eq_of_notMem (by simp),extend_last]
    refine prod_congr rfl fun j hj => ?_
    rw [extend_prev (mem_range.mp hj)]
  rw [he,prod_range_succ,prod_mul_distrib,prod_const,card_range]
  simp only [id_eq]
  field_simp

private theorem mass_limit (b : ℕ → ℝ) {n m : ℕ} (hm : m ≤ n) :
    Tendsto (fun t => mass (n+1) (extend n b t) m) atTop (𝓝 (mass n b m)) := by
  have hs := tendsto_finsetSum (range (n+1)) (fun k hk => (old_weight b hk).abs.mul_const
    (b k ^ m))
  have hg := (new_weight b n).abs
  rw [abs_zero] at hg
  have hn : Tendsto (fun t => |weight (n+1) (extend n b t) (n+1)| * t^m) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact mul_nonneg (abs_nonneg _) (pow_nonneg ht m)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [abs_mul,abs_pow,abs_of_nonneg (zero_le_one.trans ht)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hm) (abs_nonneg _)
  have h := hs.add hn
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mass,sum_range_succ _ (n+1),extend_last]
  refine congrArg (fun x => x + |weight (n+1) (extend n b t) (n+1)| * t^m)
    (sum_congr rfl fun k hk => ?_)
  rw [extend_prev (mem_range.mp hk)]

private theorem choose_node (n : ℕ) (b : ℕ → ℝ) :
    ∃ t : ℝ, b n < t ∧ 2^(n+1) ≤ t ∧
      ∀ k ∈ range (n+1),
        dist (weight (n+1) (extend n b t) k) (weight n b k) < (1/2:ℝ)^n ∧
        dist (mass (n+1) (extend n b t) k) (mass n b k) < (1/2:ℝ)^n := by
  have hε : 0 < (1/2:ℝ)^n := by positivity
  apply Eventually.exists (f := atTop)
  refine (eventually_gt_atTop _).and ((eventually_ge_atTop _).and ?_)
  refine (eventually_all_finset _).mpr fun k hk => ?_
  exact (Metric.tendsto_nhds.mp (old_weight b hk) _ hε).and
    (Metric.tendsto_nhds.mp (mass_limit b (Nat.le_of_lt_succ (mem_range.mp hk))) _ hε)

private theorem geometric_limit (f : ℕ → ℝ) (k : ℕ)
    (h : ∀ n, k ≤ n → dist (f (n+1)) (f n) < (1/2:ℝ)^n) :
    ∃ x, Tendsto f atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Real.norm_of_nonneg dist_nonneg,dist_comm]
  exact (h n hn).le

-- Freeze each chosen node. Only initial segments enter the products,
-- so the stabilized sequence has the same finite interpolation rules.
private theorem rows :
    ∃ (b : ℕ → ℝ) (a : ℕ → ℕ → ℝ),
      (∀ k, 2^k ≤ b k) ∧ (∀ n m, m ≤ n → ∑ k ∈ range (n+1), a n k * (-b k)^m = 1) ∧
      (∀ m : ℕ, ∃ C : ℝ, ∀ n, ∑ k ∈ range (n+1), |a n k| * b k ^ m ≤ C) ∧
      (∀ k, ∃ l, Tendsto (fun n => a n k) atTop (𝓝 l)) := by
  choose t ht using choose_node
  let D : ℕ → ℕ → ℝ := Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
    (fun n d => extend n d (t n d))
  let b := fun k => D k k
  have hstep (n : ℕ) : D (n+1) = extend n (D n) (t n (D n)) := rfl
  have hlast (n : ℕ) : b (n+1) = t n (D n) := extend_last _ _ _
  have hstable (k n : ℕ) (hk : k ≤ n) : D n k = b k := by
    induction n, hk using Nat.le_induction with
    | base => rfl
    | succ n hkn ih =>
      rw [hstep,extend_prev (Nat.lt_succ_of_le hkn),ih]
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun n => by
    rw [hlast]
    exact (ht n (D n)).1
  have hw (n k : ℕ) (hk : k ∈ range (n+1)) : weight n b k = weight n (D n) k := by
    unfold weight
    refine prod_congr rfl fun j hj => ?_
    rw [hstable j n (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)),
      hstable k n (Nat.le_of_lt_succ (mem_range.mp hk))]
  refine ⟨b,fun n => weight n (D n),?_,?_,?_,?_⟩
  · rintro (_|n)
    · rw [pow_zero]
      exact le_rfl
    rw [hlast]
    exact (ht n (D n)).2.1
  · intro n m hm
    rw [← exact_moment b hb n m hm]
    exact sum_congr rfl fun k hk => by rw [hw n k hk]
  · intro m
    obtain ⟨l,hl⟩ := geometric_limit (fun n => mass n (D n) m) m
      (fun n hn => ((ht n (D n)).2.2 m (mem_range.mpr (Nat.lt_succ_of_le hn))).2)
    obtain ⟨C,hC⟩ := hl.bddAbove_range
    refine ⟨C,fun n => le_trans (le_of_eq ?_) (hC (Set.mem_range_self n))⟩
    exact sum_congr rfl fun k hk => by rw [hstable k n (Nat.le_of_lt_succ (mem_range.mp hk))]
  · intro k
    exact geometric_limit _ k
      (fun n hn => ((ht n (D n)).2.2 k (mem_range.mpr (Nat.lt_succ_of_le hn))).1)

end Reflection

/-- Weights for a reflection series. Each moment is absolutely convergent
and reproduces the corresponding derivative at the flat face. -/
theorem reflection_weights :
    ∃ b a : ℕ → ℝ, (∀ k, 1 ≤ b k) ∧ ∀ m : ℕ, HasSum (fun k => a k * (-b k)^m) 1 := by
  obtain ⟨b,w,hb,he,hm,hw⟩ := Reflection.rows
  choose a ha using hw
  have hb' (k : ℕ) : 1 ≤ b k := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (hb k)
  have hb0 (k : ℕ) : 0 ≤ b k := zero_le_one.trans (hb' k)
  refine ⟨b,a,hb',fun m => ?_⟩
  obtain ⟨C,hC⟩ := hm (m+1)
  have hC0 : 0 ≤ C := le_trans (sum_nonneg
    (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg (hb0 k) _))) (hC 0)
  let F := fun n k => if k ∈ range (n+1) then w n k * (-b k)^m else 0
  let G := fun k => a k * (-b k)^m
  have hlim (k : ℕ) : Tendsto (fun n => F n k) atTop (𝓝 (G k)) := by
    refine ((ha k).mul_const ((-b k)^m)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hn))).symm
  -- One extra absolute moment and b k ≥ 2^k give a summable majorant.
  have hbound (n k : ℕ) : ‖F n k‖ ≤ C * (1/2:ℝ)^k := by
    by_cases hk : k ∈ range (n+1)
    · have h := (single_le_sum
        (f := fun j => |w n j| * b j ^ (m+1))
        (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (hb0 j) _)) hk).trans (hC n)
      simp only [F,ite_eq_left hk,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg (hb0 k)]
      rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      rw [pow_succ,← mul_assoc] at h
      exact le_trans (mul_le_mul_of_nonneg_left (hb k)
        (mul_nonneg (abs_nonneg _) (pow_nonneg (hb0 k) m))) h
    simp only [F,ite_eq_right hk,norm_zero]
    positivity
  have hs := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left C
  have hsum : Summable G := Summable.of_norm_bounded_eventually hs (Eventually.of_forall
    fun k => le_of_tendsto (hlim k).norm (Eventually.of_forall fun n => hbound n k))
  have ht := tendsto_tsum_of_dominated_convergence (f := F) (g := G) hs hlim
    (Eventually.of_forall hbound)
  have hvalue : Tendsto (fun n => ∑' k, F n k) atTop (𝓝 1) := by
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [tsum_eq_sum (s := range (n+1)) (fun k hk => ite_eq_right hk),← he n m hn]
    exact sum_congr rfl fun k hk => ite_eq_left hk
  exact tendsto_nhds_unique ht hvalue ▸ hsum.hasSum

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
