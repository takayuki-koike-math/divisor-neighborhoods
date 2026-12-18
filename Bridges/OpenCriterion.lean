module

public import Bridges.OpenKahler
public import Bridges.LectureCriterion

/-!
# Section 4 on an arbitrary ambient complex manifold

Use ANNS's open atlas for the Kähler neighborhood, which can be
different from the domain of the potential and from the domain of the
unitary flat bundle. All sheaves in the hypotheses are still those on
the original space. Only the integration takes place on a shrink.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


/-- A flat isomorphism on the specified thickening, on X, implies the
rank bound and the vanishing on regular levels near the support. -/
theorem shrink_at_order (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    ∀ μ : ℕ, β + 1 ≤ (μ : ℝ) →
    let k := Ideals.orderFor (mMax D hY) μ
    FlatNear h (supportAnalytic A D) k (onDivisor h hd k) →
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      (∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
        ∀ x ∈ levelSet Φ (V \ Y) s, TangentialZero (H n) Φ x := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro Y hs hp ht hb hg μ hμ k he
  let F := WeilFrames.choose A hd
  let L := F.frames.bundle h
  let G := F.frames.equations h
  obtain ⟨I,V,ho,hc,b,hb'⟩ := he
  obtain ⟨τ,⟨e⟩⟩ := (Line.iso_iff h (supportAnalytic A D) (Line.covers_support F)
    k L ho hc b).mp hb'
  let p := Line.divisorCommon h hd ho hc b
  let R := EqualNormRefinement.comparison L p Prod.snd (fun _ _ hi => hi.2)
  have hΦ := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  obtain ⟨O,hO,⟨Ω⟩⟩ := hk.realize h
  obtain ⟨H₀,hg'⟩ := F.exists_reference h hY hg
  obtain ⟨B,_,ha⟩ := F.jet_data h hY hne
  obtain ⟨W,hw,hi,hc',hw',hr,hflat⟩ := Shrink.at_order F.cover hO Ω G H₀ ha
    hn hY (support_nonempty A hne) hU hu hΦ ht hb hg'
    R p.covers τ hμ e
  refine ⟨W,hw,hi,hc',hw'.trans inter_subset_left,?_,hflat⟩
  intro x hx
  have hx' : x ∈ U \ Y := ⟨(hw' (subset_closure hx.1)).1,hx.2⟩
  rw [hessian_rank (hΦ.at_point (hU.sdiff hY.isClosed) hx')]
  exact hr x hx

/-- The original open neighborhood hypothesis of v7, with the rank
condition required arbitrarily close to the divisor. -/
theorem local_obstruction (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, 2 ≤ (complexHessian n Φ x).rank) →
    ∀ μ : ℕ, β + 1 ≤ (μ : ℝ) →
      ∀ k ≥ Ideals.orderFor (mMax D hY) μ,
        ¬ FlatNear h (supportAnalytic A D) k (onDivisor h hd k) := by
  let := h.charted
  intro Y hs hp ht hb hg hr μ hμ k hk' he
  obtain ⟨x,hx⟩ := hr.exists
  have hn : 2 ≤ n := hx.trans ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin n))
  obtain ⟨V,ho,hi,_,_,hr',_⟩ := shrink_at_order h hd hn hne hk hY hU hu hs hp ht hb hg μ hμ
    (Line.flatNear_mono h hd hk' he)
  obtain ⟨z,hz,hz'⟩ := (hr.and_eventually (eventually_punctured ho hi)).exists
  exact (hr' z hz').not_gt hz

/-- Corollary 4.3 on X, with one lift in place of infinite type. -/
theorem corollary_4_3_local (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    ∀ μ : ℕ, β + 1 ≤ (μ : ℝ) →
    let k := Ideals.orderFor (mMax D hY) μ
    FlatNear h (supportAnalytic A D) k (onDivisor h hd k) →
      ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
        (∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
        (∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
          let S := levelSet Φ (V \ Y) s
          S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
            LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S) ∧
        ∃ s, IsLeviFlatBasis h Φ V Y s := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro Y hs hp ht hb hg μ hμ k he
  obtain ⟨V,ho,hi,hK,hsub,hr,hflat⟩ :=
    shrink_at_order h hd hn hne hk hY hU hu hs hp ht hb hg μ hμ he
  have hsd : V \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (subset_closure.trans hsub)
  obtain ⟨x,hx⟩ := support_nonempty A hne
  have hx' : ¬∀ᶠ z in 𝓝 x, z ∈ Y := by
    intro h'
    have hi' : x ∈ interior Y := mem_interior_iff_mem_nhds.mpr h'
    rw [show interior Y = ∅ from (WeilFrames.choose A hd).frames.empty_interior] at hi'
    exact hi'
  have h₁ := levels_nonempty hY.isClosed ho hi (hs.continuousOn.mono hsd) ht hx hx'
  have hvc : V ⊆ interior (closure V) := interior_maximal subset_closure ho
  have h₂ := levels_compact hY.isClosed hU hs.continuousOn ht hK (hi.trans hvc) hsub
  obtain ⟨B,hB⟩ := (hK.diff ho).bddAbove_image (hs.continuousOn.mono (sdiff_subset_sdiff hsub hi))
  have hl : ∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
      let S := levelSet Φ (V \ Y) s
      S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
        LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S := by
    filter_upwards [h₁,h₂,hflat,eventually_gt_atTop B] with s hns hcs hfs hsB
    intro hreg
    have hlevel : CompactLeviFlatLevel (H n) Φ (V \ Y) s := by
      refine ⟨hns,?_,hreg,?_,hfs hreg⟩
      · have heq : levelSet Φ (V \ Y) s = levelSet Φ (interior (closure V) \ Y) s := by
          ext z
          refine ⟨fun hh => ⟨⟨hvc hh.1.1,hh.1.2⟩,hh.2⟩,?_⟩
          rintro ⟨⟨hz,hn'⟩,heq⟩
          refine ⟨⟨?_,hn'⟩,heq⟩
          exact of_not_not fun hz' => hsB.not_ge (hB ⟨z,⟨interior_subset hz,hz'⟩,heq⟩)
        rwa [heq]
      intro z hz
      exact slice_of_regular (ho.sdiff hY.isClosed) (hs.mono hsd) hz (hreg z hz)
    exact ⟨hns,hlevel.compact,level_geometry h (ho.sdiff hY.isClosed) (hs.mono hsd) hlevel⟩
  exact ⟨V,ho,hi,hK,hsub,hr,hl,basis_of_high_levels h hY.isClosed hU ho hi hK hsub ht hs hl⟩

end DivisorNeighborhoods.VersionSeven
