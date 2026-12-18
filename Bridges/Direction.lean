module

public import Bridges.Germs
public import Mathlib.Analysis.Analytic.Order

/-!
# A locally uniform order bound in one complex direction

Choose a line on which the analytic germ does not vanish identically.
The first nonzero derivative on this line remains nonzero on nearby
parallel lines. The direction can be chosen separately at each center.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Germs
open Filter Set Oka
open scoped Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → ℂ}

def slice (f : E → ℂ) (x v : E) (t : ℂ) := f (x + t • v)

theorem slice_analytic (hf : AnalyticAt ℂ f x) (v : E) :
    AnalyticAt ℂ (slice f x v) 0 :=
  hf.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)

theorem slice_germ (hf : AnalyticAt ℂ f x) (v : E) :
    deriv (slice f x v) =ᶠ[𝓝 0] slice (fun y => fderiv ℂ f y v) x v := by
  let g : ℂ → E := fun t => x + t • v
  have hg : Tendsto g (𝓝 0) (𝓝 x) := by
    simpa [g] using ((show Continuous g by unfold g; fun_prop).continuousAt (x := 0)).tendsto
  filter_upwards [hg.eventually hf.eventually_analyticAt] with t ht
  have hd : HasDerivAt g v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).deriv

theorem directional_analytic (hf : AnalyticAt ℂ f x) (v : E) (n : ℕ) :
    AnalyticAt ℂ (fun y => iteratedDeriv n (slice f y v) 0) x := by
  induction n generalizing f with
  | zero => simpa [slice] using hf
  | succ n ih =>
    have h : AnalyticAt ℂ (fun y => fderiv ℂ f y v) x :=
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv
    apply (ih h).congr
    filter_upwards [hf.eventually_analyticAt] with y hy
    rw [iteratedDeriv_succ']
    exact (slice_germ hy v).symm.iteratedDeriv_eq n

open _root_.Metric

/-- Choose a point in a small ball where f is nonzero and apply the
one-variable identity theorem, as in Oka's regular-direction argument. -/
theorem slice_exists (hf : AnalyticAt ℂ f x) (hn : ¬∀ᶠ z in 𝓝 x, f z = 0) :
    ∃ v : E, analyticOrderAt (slice f x v) 0 ≠ ⊤ := by
  obtain ⟨δ,hδ,hf'⟩ := eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  obtain ⟨y,hy,hfy⟩ : ∃ y ∈ ball x (δ / 2), f y ≠ 0 := by
    by_contra! h
    exact hn (mem_of_superset (ball_mem_nhds _ (half_pos hδ)) h)
  let v := y - x
  have hv : ‖v‖ < δ / 2 := by simpa only [v,mem_ball,dist_eq_norm] using hy
  have ha : AnalyticOnNhd ℂ (slice f x v) (ball 0 2) := by
    intro t ht
    have htx : x + t • v ∈ ball x δ := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
      have ht' : ‖t‖ < 2 := mem_ball_zero_iff.mp ht
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
        (by nlinarith)
    have ha : AnalyticAt ℂ (fun s : ℂ => x + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hf' _ htx).comp_of_eq ha rfl
  refine ⟨v,fun hz => ?_⟩
  have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self (by norm_num))
    (analyticOrderAt_eq_top.mp hz)
  exact hfy (by simpa [slice,v] using he (show (1 : ℂ) ∈ ball 0 2 by simp))

theorem slice_uniform (hf : AnalyticAt ℂ f x) (hn : ¬∀ᶠ z in 𝓝 x, f z = 0) :
    ∃ (v : E) (k : ℕ), ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y ∧
      analyticOrderAt (slice f y v) 0 < ((k+1 : ℕ) : ℕ∞) := by
  obtain ⟨v,hv⟩ := slice_exists hf hn
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hv
  have h0 := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (slice_analytic hf v)).mp hk.symm).2
  refine ⟨v,k,?_⟩
  filter_upwards [hf.eventually_analyticAt,
    (directional_analytic hf v k).continuousAt.eventually_ne h0] with y hy hne
  refine ⟨hy,lt_of_not_ge fun h => hne ?_⟩
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (slice_analytic hy v)).mp h k (Nat.lt_succ_self k)

end DivisorNeighborhoods.Germs
