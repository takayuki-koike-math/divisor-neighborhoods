module

public import Bridges.Direction

/-!
# Bounding ANNS branch multiplicities on an open neighborhood

In Oka's germ ring each normalized branch power divides the equation.
Restricting the identity to a complex line bounds the multiplicity by
its one-dimensional analytic order. The order estimate from Direction
therefore bounds all branches, even when their number jumps.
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

theorem nonzero_germ_iff (hf : AnalyticAt ℂ f x) :
    germAt f x hf ≠ 0 ↔ ¬∀ᶠ y in 𝓝 x, f y = 0 :=
  not_congr (germAt_eq_iff hf (show AnalyticAt ℂ (fun _ => (0 : ℂ)) x from analyticAt_const))

theorem germAt_power_mul {g h : E → ℂ} (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (k : ℕ) :
    germAt (g ^ k * h) x ((hg.pow k).mul hh) = germAt g x hg ^ k * germAt h x hh := by
  apply Subtype.ext
  change (↑((fun z => g (z+x)) ^ k * (fun z => h (z+x))) : Germ (𝓝 (0 : E)) ℂ) =
    (↑(fun z => g (z+x)) : Germ (𝓝 (0 : E)) ℂ) ^ k * ↑(fun z => h (z+x))
  rw [Germ.coe_mul,Germ.coe_pow]

theorem order_of_power (hf : AnalyticAt ℂ f x) {k : ℕ} {a : HolGerm E}
    (hu : ¬IsUnit a) (hd : a ^ k ∣ germAt f x hf) (v : E) :
    (k : ℕ∞) ≤ analyticOrderAt (slice f x v) 0 := by
  obtain ⟨b,hb⟩ := hd
  obtain ⟨g,hg,rfl⟩ := exists_germAt_representative a x
  obtain ⟨h,hh,rfl⟩ := exists_germAt_representative b x
  have h0 : g x = 0 := by
    by_contra hne
    exact hu (HolGerm.isUnit_of_value_ne_zero _ (by rwa [germAt_value]))
  rw [← germAt_power_mul hg hh k] at hb
  have he := (germAt_eq_iff hf ((hg.pow k).mul hh)).mp hb
  have ht : Tendsto (fun t : ℂ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℂ => x + t • v) by fun_prop).continuousAt.tendsto
      (x := 0)
  have hline : slice f x v =ᶠ[𝓝 0] (slice g x v) ^ k * slice h x v := he.comp_tendsto ht
  have h₁ : 1 ≤ analyticOrderAt (slice g x v) 0 :=
    Order.one_le_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨slice_analytic hg v,
      by simp [slice,h0]⟩)
  rw [analyticOrderAt_congr hline,analyticOrderAt_mul ((slice_analytic hg v).pow k)
    (slice_analytic hh v),analyticOrderAt_pow (slice_analytic hg v)]
  exact le_trans (by simpa using nsmul_le_nsmul_right h₁ k) le_self_add

variable [FiniteDimensional ℂ E]

theorem power_dvd {a r : HolGerm E} (ha : a ≠ 0) (hr : r ∈ branches a) :
    r ^ multiplicity a r ∣ a := by
  have h : principal a ≤ principal r ^ multiplicity a r := by
    rw [divisor_eq_product ha]
    exact Ideal.prod_le_inf.trans (Finset.inf_le hr)
  have hd : a ∈ principal r ^ multiplicity a r := h (Ideal.subset_span (Set.mem_singleton _))
  rwa [principal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hd

theorem multiplicity_le_order (hf : AnalyticAt ℂ f x) (hn : germAt f x hf ≠ 0)
    {r : HolGerm E} (hr : r ∈ branches (germAt f x hf)) (v : E) :
    (multiplicity (germAt f x hf) r : ℕ∞) ≤ analyticOrderAt (slice f x v) 0 :=
  order_of_power hf (branch_prime hr).not_isUnit (power_dvd hn hr) v

theorem local_multiplicity_bound (hf : AnalyticAt ℂ f x) (hn : ¬∀ᶠ z in 𝓝 x, f z = 0) :
    ∃ k : ℕ, ∀ᶠ y in 𝓝 x, ∃ hy : AnalyticAt ℂ f y,
      germAt f y hy ≠ 0 ∧ maxMultiplicity (germAt f y hy) ≤ k := by
  obtain ⟨v,k,hk⟩ := slice_uniform hf hn
  refine ⟨k+1,?_⟩
  filter_upwards [hk] with y hy
  have hne : germAt f y hy.1 ≠ 0 := by
    rw [nonzero_germ_iff]
    intro he
    have ht : Tendsto (fun t : ℂ => y + t • v) (𝓝 0) (𝓝 y) := by
      simpa using ((show Continuous (fun t : ℂ => y + t • v) by fun_prop).continuousAt
        (x := 0)).tendsto
    have htop : analyticOrderAt (slice f y v) 0 = ⊤ := analyticOrderAt_eq_top.mpr (ht.eventually he)
    exact hy.2.not_ge (htop.symm ▸ le_top)
  refine ⟨hy.1,hne,max_le (Nat.succ_pos _) (Finset.sup_le fun r hr => ?_)⟩
  exact ENat.natCast_le_natCast.mp ((multiplicity_le_order hy.1 hne hr v).trans hy.2.le)

end DivisorNeighborhoods.Germs
