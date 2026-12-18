module

public import Bridges.RegularValues
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A neighborhood basis from the high regular levels of Φ

For a fixed shrink V relatively compact in U, the superlevels with Y
adjoined are open. High superlevels avoid the outer frontier. At a
regular value their frontier is exactly the indicated level set.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Filter Set
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {M : Type} [TopologicalSpace M] {U V Y : Set M} {Φ : M → ℝ} {t s : ℝ}

def superlevel (Φ : M → ℝ) (V Y : Set M) (t : ℝ) :=
  {x ∈ V | x ∈ Y ∨ t < Φ x}

omit [TopologicalSpace M] in
theorem subset_superlevel (h : Y ⊆ V) : Y ⊆ superlevel Φ V Y t :=
  fun _ hx => ⟨h hx,.inl hx⟩

theorem open_superlevel (hV : IsOpen V) (hY : IsClosed Y) (hf : ContinuousOn Φ (V \ Y))
    (ht : Tendsto Φ (punctured Y) atTop) (t : ℝ) : IsOpen (superlevel Φ V Y t) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,hx'⟩
  by_cases hy : x ∈ Y
  · have hm := eventually_inf_principal.mp (ht.eventually (eventually_gt_atTop t))
    filter_upwards [hV.mem_nhds hx,mem_nhdsSet_iff_forall.mp hm x hy] with z hz he
    exact ⟨hz,or_iff_not_imp_left.mpr he⟩
  · have hc := hf.continuousAt ((hV.sdiff hY).mem_nhds ⟨hx,hy⟩)
    filter_upwards [hV.mem_nhds hx,hc.tendsto.eventually_const_lt
      (hx'.resolve_left hy)] with z hz he
    exact ⟨hz,.inr he⟩

theorem le_of_mem_closure_superlevel (hU : IsOpen U) (hY : IsClosed Y)
    (hf : ContinuousOn Φ (U \ Y)) {x : M} (hx : x ∈ closure (superlevel Φ V Y t))
    (hu : x ∈ U) (hy : x ∉ Y) : t ≤ Φ x := by
  by_contra! he
  have hm := (hU.sdiff hY).mem_nhds (show x ∈ U \ Y from ⟨hu,hy⟩)
  obtain ⟨z,hz,hz',hlt⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (Eventually.and hm ((hf.continuousAt hm).tendsto.eventually_lt_const he))).exists
  exact hlt.not_gt (hz.2.resolve_left hz'.2)

theorem high_closure_subset (hU : IsOpen U) (hY : IsClosed Y)
    (hf : ContinuousOn Φ (U \ Y)) (hk : IsCompact (closure V)) (hv : closure V ⊆ U)
    {W : Set M} (hw : W ∈ 𝓝ˢ Y) : ∀ᶠ t in atTop, closure (superlevel Φ V Y t) ⊆ W := by
  obtain ⟨O,how,ho,hy⟩ := mem_nhdsSet.mp hw
  obtain ⟨b,hb⟩ := (hk.diff ho).bddAbove_image (hf.mono (sdiff_subset_sdiff hv hy))
  filter_upwards [eventually_gt_atTop b] with t ht
  intro x hx
  have hcl : x ∈ closure V := closure_mono (show superlevel Φ V Y t ⊆ V from fun _ h => h.1) hx
  apply how
  by_contra hn
  have hh := le_of_mem_closure_superlevel hU hY hf hx (hv hcl) (mt (@hy x) hn)
  exact ht.not_ge (hh.trans (hb ⟨x,⟨hcl,hn⟩,rfl⟩))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

theorem frontier_superlevel (hV : IsOpen V) (hY : IsClosed Y)
    (hf : ContinuousOn Φ (V \ Y)) (ht : Tendsto Φ (punctured Y) atTop)
    (hcl : closure (superlevel Φ V Y t) ⊆ V) (hr : RegularValue E Φ (V \ Y) t) :
    frontier (superlevel Φ V Y t) = levelSet Φ (V \ Y) t := by
  rw [(open_superlevel hV hY hf ht t).frontier_eq]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    have h := hcl hx
    have hy : x ∉ Y := fun he => hn ⟨h,.inl he⟩
    exact ⟨⟨h,hy⟩,le_antisymm (not_lt.mp (fun he => hn ⟨h,.inr he⟩))
      (le_of_mem_closure_superlevel hV hY hf hx h hy)⟩
  · intro hx
    refine ⟨?_,fun h => (h.2.resolve_left hx.1.2).ne hx.2.symm⟩
    by_contra hn
    apply hr x hx
    let c := chartAt E x
    have hs : x ∈ c.source := mem_chart_source E x
    have hc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      simpa only [c.left_inv hs] using (c.continuousAt_symm (c.map_source hs)).tendsto
    have hl : IsLocalMax (localFn E Φ x) (c x) := by
      have he : localFn E Φ x (c x) = t := (congrArg Φ (c.left_inv hs)).trans hx.2
      filter_upwards [hc.eventually (hV.eventually_mem hx.1.1),
        hc.eventually (isClosed_closure.isOpen_compl.eventually_mem hn)] with z hz hn'
      change Φ (c.symm z) ≤ localFn E Φ x (c x)
      rw [he]
      exact not_lt.mp fun h => hn' (subset_closure ⟨hz,.inr h⟩)
    exact hl.fderiv_eq_zero

end DivisorNeighborhoods.Kahler
