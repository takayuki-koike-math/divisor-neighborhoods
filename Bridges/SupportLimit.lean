module

public import Bridges.TraceRealSupport

/-! # Continuity of the local retraction used in the comparison on the support

Near a zero the step has length at most the decrease of a continuous
nonnegative function φ. Work on a smaller open set stable under the step.
The tail from any iterate has length bounded by φ at that iterate. This
gives continuity of the limit without a uniform choice of a convergence rate.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace

open Set Filter Topology
open scoped Classical
set_option maxHeartbeats 800000

variable {E : Type} [MetricSpace E] [CompleteSpace E] {a : E} {f : E → ℝ}

/-- A local retraction onto the zero set from the Łojasiewicz step estimate. -/
theorem retract_of_descent (ha : f a = 0)
    (T : E → E) (φ : E → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hz : ∀ x, φ x = 0 ↔ f x = 0)
    (h : ∀ᶠ x in 𝓝 a, ContinuousAt T x ∧ ContinuousAt φ x ∧
      dist x (T x) ≤ φ x - φ (T x) ∧ (T x = x → f x = 0)) :
    ∃ r : E → E, ∀ᶠ x in 𝓝 a, ContinuousAt r x ∧ f (r x) = 0 ∧ (f x = 0 → r x = x) := by
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_ball.mem_iff.mp h
  let V := {x | dist x a + φ x < ε}
  have va : a ∈ V := by simpa [V,(hz a).mpr ha] using hε
  have vb : V ⊆ Metric.ball a ε := fun x hx =>
    lt_of_le_of_lt (le_add_of_nonneg_right (hφ x)) hx
  have vo : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx =>
    ((continuousAt_id.dist continuousAt_const).add
      (hb (vb hx)).2.1).eventually_lt continuousAt_const hx
  have hd {x : E} (hx : x ∈ V) := (hb (vb hx)).2.2.1
  have vs : MapsTo T V V := by
    intro x hx
    change dist (T x) a + φ (T x) < ε
    change dist x a + φ x < ε at hx
    have he := hd hx
    rw [dist_comm] at he
    linarith [dist_triangle (T x) x a]
  have vi {x : E} (hx : x ∈ V) (m : ℕ) : T^[m] x ∈ V := vs.iterate m hx
  have vc {x : E} (hx : x ∈ V) (m : ℕ) : ContinuousAt T^[m] x := by
    induction m with
    | zero => exact continuousAt_id
    | succ m ih =>
      rw [Function.iterate_succ']
      exact (hb (vb (vi hx m))).1.comp ih
  have length {x : E} (hx : x ∈ V) {m k : ℕ} (hle : m ≤ k) :
      dist (T^[m] x) (T^[k] x) ≤ φ (T^[m] x) - φ (T^[k] x) := by
    induction k, hle using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [Function.iterate_succ_apply']
      linarith [dist_triangle (T^[m] x) (T^[k] x) (T (T^[k] x)),hd (vi hx k)]
  have conv (x : E) (hx : x ∈ V) : ∃ y : E, Tendsto (fun m : ℕ => T^[m] x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    let b (m : ℕ) := φ (T^[m] x)
    have hab : Antitone b := fun i j hij =>
      sub_nonneg.mp ((dist_nonneg).trans (length hx hij))
    have hb' : BddBelow (range b) := ⟨0,by rintro _ ⟨i,rfl⟩; exact hφ _⟩
    have ht := tendsto_atTop_ciInf hab hb'
    apply Metric.cauchySeq_iff'.mpr
    intro δ hδ
    obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).exists
    refine ⟨m,fun n hn => ?_⟩
    rw [dist_comm]
    apply lt_of_le_of_lt (length hx hn)
    change b m - b n < δ
    linarith [ciInf_le hb' n]
  let r (x : E) := if hx : x ∈ V then (conv x hx).choose else x
  have ht {x : E} (hx : x ∈ V) : Tendsto (fun m : ℕ => T^[m] x) atTop (𝓝 (r x)) := by
    simp only [r,dite_eq_left hx]
    exact (conv x hx).choose_spec
  have tail {x : E} (hx : x ∈ V) (m : ℕ) : dist (T^[m] x) (r x) ≤ φ (T^[m] x) := by
    apply le_of_tendsto (tendsto_const_nhds.dist (ht hx))
    filter_upwards [eventually_ge_atTop m] with k hk
    exact (length hx hk).trans (sub_le_self _ (hφ _))
  have rb {x : E} (hx : x ∈ V) : r x ∈ Metric.ball a ε := by
    have h0 : dist x (r x) ≤ φ x := tail hx 0
    rw [Metric.mem_ball,dist_comm]
    apply lt_of_le_of_lt (dist_triangle a x (r x))
    rw [dist_comm a x]
    exact lt_of_le_of_lt (add_le_add le_rfl h0) hx
  have zero {x : E} (hx : x ∈ V) : f (r x) = 0 := by
    apply (hb (rb hx)).2.2.2
    apply tendsto_nhds_unique ((hb (rb hx)).1.tendsto.comp (ht hx))
    simpa only [Function.comp_def,Function.iterate_succ_apply'] using
      (ht hx).comp (tendsto_add_atTop_nat 1)
  refine ⟨r,?_⟩
  filter_upwards [vo.eventually_mem va] with x hx
  refine ⟨?_,zero hx,fun hfx => ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hδ' : 0 < δ / 3 := by positivity
    have hc := (hb (rb hx)).2.1.tendsto.comp (ht hx)
    rw [(hz _).mpr (zero hx)] at hc
    obtain ⟨m,hm⟩ := (hc.eventually (gt_mem_nhds hδ')).exists
    change φ (T^[m] x) < δ / 3 at hm
    have he := ((hb (vb (vi hx m))).2.1.comp (vc hx m)).eventually_lt
      continuousAt_const hm
    filter_upwards [vo.eventually_mem hx, he, Metric.tendsto_nhds.mp
      (vc hx m).tendsto _ hδ'] with y hy hy' hyx
    change φ (T^[m] y) < δ / 3 at hy'
    have htail := tail hy m
    rw [dist_comm] at htail
    linarith [dist_triangle (r y) (T^[m] y) (r x),
      dist_triangle (T^[m] y) (T^[m] x) (r x),tail hx m]
  · have h0 : dist x (r x) ≤ φ x := tail hx 0
    rw [(hz _).mpr hfx] at h0
    exact (dist_le_zero.mp h0).symm

end DivisorNeighborhoods.Trace
