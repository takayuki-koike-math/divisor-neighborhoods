module

public import Bridges.EdgeDomain

/-!
# The ANNS realization on one common neighborhood

The truncation thresholds here form a full tail. No properness, sign,
plurisubharmonicity or auxiliary curvature bound is needed for the
signed identities.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


open MeasureTheory Exterior
variable {u : X → ℝ} {Y : Set X} {μ : ℕ}


theorem truncate_power {c : ℝ} (hc : 0 ≤ c) (hg : WeilPower A D Φ β) :
    WeilPower A D (Cutoff.truncate c ∘ Φ) β := by
  intro x hx
  obtain ⟨W,hx',f,B,hB,h⟩ := hg x hx
  refine ⟨W,hx',f,B,hB,?_⟩
  filter_upwards [h] with y hy hn
  rw [Function.comp_apply]
  by_cases he : c ≤ Φ y
  · exact (Cutoff.truncate_le_sub he).trans ((sub_le_self _ hc).trans (hy hn))
  rw [Cutoff.truncate_zero (le_of_not_ge he)]
  positivity

/-- A common domain for every sufficiently high truncation. -/
theorem truncation_tail (hY : IsCompact (supportOf A D)) (hU : IsOpen U)
    (hy : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∀ᶠ c : ℝ in atTop, 0 < c ∧
        let u := Cutoff.truncate c ∘ Φ
        OuterZero u V Y ∧ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (V \ Y) ∧
        (Plurisubharmonic h Φ (U \ Y) → Plurisubharmonic h u (V \ Y)) ∧
        (∀ β : ℝ, WeilPower A D Φ β → WeilPower A D u β) := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  intro Y hs
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_between hY hU hy
  let V := interior K
  have ho : IsOpen V := isOpen_interior
  have hcl : closure V ⊆ K := closure_minimal interior_subset hK.isClosed
  have hcv := hK.of_isClosed_subset isClosed_closure hcl
  have hm : V \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (interior_subset.trans hsub)
  have hr : K \ V ⊆ U \ Y := sdiff_subset_sdiff hsub hi
  obtain ⟨B,hB⟩ := (hK.diff ho).bddAbove_image (hs.continuousOn.mono hr)
  refine ⟨V,ho,hi,hcv,hcl.trans hsub,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop B] with c hc hc'
  refine ⟨hc,?_⟩
  intro u
  have hz : OuterZero u V Y := by
    intro y hy'
    have hky : y ∈ K \ V := ⟨hcl hy'.1,fun h => hy'.2 (ho.interior_eq.symm ▸ h)⟩
    have hlt : Φ y < c := lt_of_le_of_lt (hB ⟨y,hky,rfl⟩) hc'
    have ht := hs.continuousOn.continuousAt ((hU.sdiff hY.isClosed).mem_nhds (hr hky))
    exact Cutoff.comp_zero ((ht.eventually (gt_mem_nhds hlt)).filter_mono
      nhdsWithin_le_nhds |>.mono fun _ hh => le_of_lt hh)
  refine ⟨hz,(Cutoff.smooth_truncate c).contMDiff.comp_contMDiffOn (hs.mono hm),?_,
    fun _ => truncate_power hc.le⟩
  intro hp
  have hp' : Plurisubharmonic h Φ (V \ Y) :=
    fun hD γ hd' hγ => hp hD γ hd' (hγ.mono_right hm)
  have e := smooth_psh_iff (u := Φ) h (ho.sdiff hY.isClosed)
  intro W hW
  exact ((smooth_psh_iff h (ho.sdiff hY.isClosed)).mp
    (truncate_psh hY ho (e.mpr ⟨hs.mono hm,hp'⟩) c)).2 hW

/-- Simultaneously for all sufficiently high truncations, all smooth
metrics on [D], and all cutoffs. In addition to the identities, the
conditional estimates can be used with the original growth hypothesis. -/
theorem localForms_chern (hne : D ≠ 0) (hn : 2 ≤ n)
    (w : Fundamental.PositiveForm h) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Nonempty (line A D).data.Metric ∧
    ∃ (V : Set X) (ho : IsOpen V), Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∀ᶠ c : ℝ in atTop, 0 < c ∧
        let u := Cutoff.truncate c ∘ Φ
        OuterZero u V Y ∧ ChernData h w V u ho hY hd ∧
        (Plurisubharmonic h Φ (U \ Y) → Plurisubharmonic h u (V \ Y)) ∧
        (∀ β : ℝ, WeilPower A D Φ β → WeilPower A D u β) := by
  let := h.charted
  intro Y hs
  obtain ⟨V,ho,hi,hc,hsub,he⟩ := truncation_tail h hY hU hy hs
  refine ⟨(line A D).data.metric_exists_countable,V,ho,hi,hc,hsub,?_⟩
  filter_upwards [he] with c hh
  obtain ⟨hc',hz,hu,hp,hg⟩ := hh
  exact ⟨hc',hz,chern_on_domain h hd hne hn w hw hY ho hi hc hu
    (hz.compact (E := H n) hY.isClosed ho hc),hp,hg⟩

end DivisorNeighborhoods.VersionSeven
