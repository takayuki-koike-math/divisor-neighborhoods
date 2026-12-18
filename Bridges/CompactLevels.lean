module

public import Bridges.Punctured

/-!
# Compact high levels of a function diverging along the support

Cap Φ at t+1 and give it that value on Y. The extension is continuous
and has exactly the same t-level. The intermediate value theorem on
one small connected set gives nonemptiness for every large t.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Filter Set
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false

variable {M : Type} [TopologicalSpace M] {Φ : M → ℝ} {Y U K : Set M}

def levelSet (Φ : M → ℝ) (S : Set M) (t : ℝ) := {x ∈ S | Φ x = t}

private def cap (Y : Set M) (Φ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  if x ∈ Y then t + 1 else min (Φ x) (t + 1)

omit [TopologicalSpace M] in
private theorem cap_eq (t : ℝ) {x : M} : cap Y Φ t x = t ↔ x ∉ Y ∧ Φ x = t := by
  by_cases hx : x ∈ Y
  · simp [cap,hx]
  · simp only [cap,hx,ite_false,not_false_eq_true,true_and]
    rcases le_total (Φ x) (t+1) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      constructor <;> intro he <;> linarith

private theorem cap_continuous (hY : IsClosed Y) (ho : IsOpen U)
    (hf : ContinuousOn Φ (U \ Y)) (ht : Tendsto Φ (punctured Y) atTop) (t : ℝ) :
    ContinuousOn (cap Y Φ t) U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases hy : x ∈ Y
  · have he := eventually_inf_principal.mp (ht.eventually (eventually_ge_atTop (t+1)))
    apply (continuousAt_const (y := t+1)).congr_of_eventuallyEq
    filter_upwards [mem_nhdsSet_iff_forall.mp he x hy] with z hz
    by_cases hz' : z ∈ Y
    · simp [cap,hz']
    · simp only [cap,hz',ite_false,min_eq_right (hz hz')]
  · have hn := (ho.sdiff hY).mem_nhds (show x ∈ U \ Y from ⟨hx,hy⟩)
    have hc : ContinuousAt (fun y => min (Φ y) (t+1)) x :=
      (hf.continuousAt hn).min (continuousAt_const (y := t+1))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    simp [cap,hz.2]

theorem levels_compact [T2Space M] (hY : IsClosed Y) (ho : IsOpen U)
    (hf : ContinuousOn Φ (U \ Y)) (ht : Tendsto Φ (punctured Y) atTop)
    (hk : IsCompact K) (hi : Y ⊆ interior K) (hsub : K ⊆ U) :
    ∀ᶠ t in atTop, IsCompact (levelSet Φ (interior K \ Y) t) := by
  obtain ⟨B,hB⟩ := (hk.diff isOpen_interior).bddAbove_image
    (hf.mono (sdiff_subset_sdiff hsub hi))
  filter_upwards [eventually_gt_atTop B] with t hBt
  have he : levelSet Φ (interior K \ Y) t = K ∩ (cap Y Φ t) ⁻¹' {t} := by
    ext x
    simp only [levelSet,mem_ofPred_eq,Set.mem_sdiff,mem_inter_iff,mem_preimage,mem_singleton_iff,cap_eq]
    constructor
    · exact fun h => ⟨interior_subset h.1.1,h.1.2,h.2⟩
    · rintro ⟨hx,hn,hxt⟩
      refine ⟨⟨?_,hn⟩,hxt⟩
      by_contra hxi
      exact hBt.not_ge (hB ⟨x,⟨hx,hxi⟩,hxt⟩)
  rw [he]
  exact hk.of_isClosed_subset (((cap_continuous hY ho hf ht t).mono hsub).preimage_isClosed_of_isClosed
    hk.isClosed isClosed_singleton) inter_subset_left

theorem levels_nonempty [LocallyConnectedSpace M] (hY : IsClosed Y) (ho : IsOpen U)
    (hi : Y ⊆ U) (hf : ContinuousOn Φ (U \ Y)) (ht : Tendsto Φ (punctured Y) atTop)
    {x : M} (hx : x ∈ Y) (hne : ¬∀ᶠ z in 𝓝 x, z ∈ Y) :
    ∀ᶠ t in atTop, (levelSet Φ (U \ Y) t).Nonempty := by
  obtain ⟨S,⟨hs,hxs,hsc⟩,hsu⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (ho.mem_nhds (hi hx))
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ S, y ∉ Y := by
    by_contra! h
    exact hne (mem_of_superset (hs.mem_nhds hxs) h)
  filter_upwards [eventually_ge_atTop (Φ y)] with t ht'
  have hmem : t ∈ Icc (cap Y Φ t y) (cap Y Φ t x) := by
    simp only [cap,hy',ite_false,hx,ite_true,mem_Icc]
    exact ⟨(min_le_left _ _).trans ht',by linarith⟩
  obtain ⟨z,hz,hze⟩ := hsc.isPreconnected.intermediate_value hy hxs
    ((cap_continuous hY ho hf ht t).mono hsu) hmem
  obtain ⟨hz',hzt⟩ := (cap_eq t).mp hze
  exact ⟨z,⟨hsu hz,hz'⟩,hzt⟩

end DivisorNeighborhoods.Kahler
