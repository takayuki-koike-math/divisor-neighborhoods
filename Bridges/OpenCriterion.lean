module

public import Bridges.OpenKahler
public import Bridges.LectureDisc
public import Bridges.LectureLevels
public import Bridges.ThickAdapted
public import Bridges.PrimitiveV7Derivative

/-!
# Section 4 on an arbitrary ambient complex manifold

Fix the unitary flat extension and the generator on Y. Use infinite
type as in the manuscript, selecting one generating lift after μ has
been chosen. The same corrected metric gives the primitive and (4.5).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


/-- Restrict a global section of the comparison module to Y. -/
abbrev restrictComparison {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : supportOf A D ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V) (k : ℕ)
    (s : Line.H0 (Line.comparisonModule h hd ho hc b k)) :
    Line.H0 (Line.comparisonModule h hd ho hc b 0) :=
  Line.Frames.down (hy := supportAnalytic A D) (hc := (Line.divisorCommon h hd ho hc b).covers)
    (Nat.zero_le k) s

/-- Infinite type in v7. The generating section may be chosen anew at
each order. Its restriction to Y must be the prescribed τ₀. -/
def InfiniteComparison
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) : Prop :=
  ∀ k : ℕ, ∃ τ : Line.H0 (Line.comparisonModule h hd ho hc b k),
    Line.Generates τ ∧ restrictComparison h hd ho hc b k τ = τ₀

/-- Lemma 4.1. The primitive identity holds near Y. The last equality
identifies the normalized curvature on the complement of Y. -/
theorem lemma_4_1_v7 (hne : D ≠ 0) (hY : IsCompact (supportOf A D))
    {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (_hτ : Line.Generates τ₀)
    (hi : InfiniteComparison h hd ho hc b τ₀) :
    letI := h.charted
    letI := h.complex ∞
    let F := WeilFrames.choose A hd
    let L := F.frames.bundle h
    let G := F.frames.equations h
    ∀ (Ω : Kahler.Form (H n) O) (H₀ : Reference L) (μ : ℕ), 1 ≤ μ →
      ∃ Hμ : Reference L,
        Estimates45 Ω.toBackground (Shrink.inside O (supportOf A D))
          (Hμ.weight F.cover G ∘ Subtype.val) (H₀.radius F.cover G ∘ Subtype.val) μ ∧
        Primitive.WithOrder (supportOf A D) (O : Set X) F.frames.W G.w
          (2*μ+1) (Hμ.curvatureForm F.cover) ∧
        ∀ x ∉ supportOf A D, Hμ.curvature F.cover x = levi (H n) (Hμ.weight F.cover G) x := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro F L G Ω H₀ μ _hμ
  let p := Line.divisorCommon h hd ho hc b
  let C := Flat.comparison L p Prod.snd (fun _ _ hj => hj.2)
  let B := EqualNormRefinement.comparison L p Prod.snd (fun _ _ hj => hj.2)
  -- First restrict the chosen section from Y_{m_max q - 1} to qD, as in (4.6).
  let k := Ideals.orderFor (mMax D hY) μ
  obtain ⟨s,hs,_⟩ := hi k
  have hk : mMax D hY * (2*μ+1) ≤ k+1 := by unfold k Ideals.orderFor; omega
  let T := Line.Frames.toThick hd (F := Line.ofLine h C) (hF := p.covers) hY hk s
  have hT : Line.Generates T := Line.Frames.toThick_generates hd
    (F := Line.ofLine h C) (hF := p.covers) hY hk hs
  obtain ⟨J,hI,hJ⟩ := F.jet_data h hY hne
  obtain ⟨a⟩ := Line.adapted_thick h hd hY p.covers C J hI T hT
  obtain ⟨Hμ,hb,hp,_⟩ := Shrink.metric_of_adapted F.cover hO Ω.toBackground G H₀ hY hJ B a
  exact ⟨Hμ,hb,hp,fun _ hx => Hμ.curvature_off F.cover G hx⟩

/-- Apply Lemmas 4.1 and 4.2 with one integer strictly above β+1.
On the smaller neighborhood the lower truncation differs from Φ by
a constant. The second conclusion records the boundary calculation. -/
theorem rank_and_levels (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U)
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀)
    (hi : InfiniteComparison h hd ho hc b τ₀) :
    letI := h.charted
    let Y := supportOf A D
    let F := WeilFrames.choose A hd
    ∀ H₀ : Reference (F.frames.bundle h),
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y,
      Φ x ≤ B * H₀.radius F.cover (F.frames.equations h) x ^ (-β)) →
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      (∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
        ∀ x ∈ levelSet Φ (V \ Y) s, TangentialZero (H n) Φ x := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro Y F H₀ hs hp ht hb hg
  obtain ⟨O,hO,⟨Ω⟩⟩ := hk.realize h
  obtain ⟨μ,hμ⟩ := exists_nat_gt (β + 1)
  have hpos : 1 ≤ μ := by exact_mod_cast (show (1:ℝ) ≤ (μ:ℝ) by linarith)
  obtain ⟨Hμ,he,_,_⟩ := lemma_4_1_v7 h hd hne hY hO ho hc b τ₀ hτ hi Ω H₀ μ hpos
  have hΦ := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  obtain ⟨V,hv,hy,hK,hsu,hr,hf⟩ := Shrink.of_metric F.cover hO Ω (F.frames.equations h) H₀
    hn hY hcY.nonempty hU hu hΦ ht hb hg hμ Hμ he
  refine ⟨V,hv,hy,hK,hsu.trans inter_subset_left,?_,hf⟩
  intro x hx
  have hx' : x ∈ U \ Y := ⟨(hsu (subset_closure hx.1)).1,hx.2⟩
  rw [hessian_rank (hΦ.at_point (hU.sdiff hY.isClosed) hx')]
  exact hr x hx

/-- Corollary 4.3 for the original potential and the fixed comparison. -/
theorem corollary_4_3_v7 (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U)
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀)
    (hi : InfiniteComparison h hd ho hc b τ₀) :
    letI := h.charted
    let Y := supportOf A D
    let F := WeilFrames.choose A hd
    ∀ H₀ : Reference (F.frames.bundle h),
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y,
      Φ x ≤ B * H₀.radius F.cover (F.frames.equations h) x ^ (-β)) →
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      (∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
        let S := levelSet Φ (V \ Y) s
        S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
          LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro Y F H₀ hs hp ht hb hg
  obtain ⟨V,ho,hi,hK,hsub,hr,hflat⟩ :=
    rank_and_levels h hd hn hne hk hY hcY hU hu ho hc b τ₀ hτ hi H₀ hs hp ht hb hg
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
  exact ⟨V,ho,hi,hK,hsub,hr,hl⟩

end DivisorNeighborhoods.VersionSeven
