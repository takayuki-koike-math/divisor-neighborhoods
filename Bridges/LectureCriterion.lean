module

public import Bridges.LecturePicard
public import Bridges.LectureMeans
public import Bridges.FiniteLevels

/-!
# The conclusions of §4 from the v7 analytic hypotheses

Plurisubharmonicity means subharmonicity on holomorphic discs. For the
level theorem one isomorphism with a unitary flat bundle at the specified
order suffices. No compatible tower or fixed cover is required.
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
    {A : ComplexGeometry.Atlas X} (h : A.Pure n) (w : Fundamental.PositiveForm h)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

/-- The exterior square need only be nonzero arbitrarily close to the
support. Both the psh test and the obstruction use intrinsic data. -/
theorem obstruction_by_forms (hw : w.Kahler) (hn : 2 ≤ n)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, square w.metric Φ x ≠ 0) →
    0 < mMax D hY ∧ ∀ μ : ℕ, β + 1 < (μ : ℝ) →
      ∀ k ≥ Ideals.orderFor (mMax D hY) μ,
        ¬ FlatNear h (supportAnalytic A D) k (onDivisor h hd k) := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb hg hr
  have hΦ := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have he := hp.nonneg h (hU.sdiff hY.isClosed) (hs.of_le (by simp))
  apply (obstruction_Pic h w hd hw hY hU hu hs he ht hb hg)
  apply (hr.and_eventually (eventually_punctured hU hu)).mono
  rintro x ⟨hnz,hx⟩
  have hf := hΦ.at_point (hU.sdiff hY.isClosed) hx
  exact lt_of_not_ge fun hl => hnz ((square_zero_at w.metric hn hf (he x hx)).mpr hl)

/-- v7 with the prescribed global section of the comparison module.
The flat extension may be given on an arbitrary open cover near Y. -/
theorem theorem_1_3_1_v7 (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let K := Ideals.orderFor (mMax D hY) (exponent β)
    1 ≤ K ∧ ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V)
      (z : Line.H0 (Line.comparisonModule h hd ho hc b 0)), Line.Generates z →
        (∀ k ≥ K, ¬ Line.extendsTo h hd ho hc b z k) ∧
        ¬ (∀ k, Line.extendsTo h hd ho hc b z k) := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb hg hr
  have he := hp.nonneg h (hU.sdiff hY.isClosed) (hs.of_le (by simp))
  exact theorem_1_3_1_comparison h w hd hw hne hY hU hu hs he ht hb hg hr

/-- Corollary 4.3 together with a basis whose frontiers are high regular
levels. The conclusion holds for the original, unmodified Φ. -/
theorem corollary_4_3_at_order (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    ∀ μ : ℕ, β + 1 < (μ : ℝ) →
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
  let F := WeilFrames.choose A hd
  let L := F.frames.bundle h
  let G := F.frames.equations h
  obtain ⟨I,V,ho,hc,b,hb'⟩ := he
  obtain ⟨τ,⟨e⟩⟩ := (Line.iso_iff h (supportAnalytic A D) (Line.covers_support F)
    k L ho hc b).mp hb'
  let p := Line.divisorCommon h hd ho hc b
  let R := EqualNormRefinement.comparison L p Prod.snd (fun _ _ hi => hi.2)
  have hΦ := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  obtain ⟨Ω,_⟩ := ((Lecture.kahler_iff w.metric).mp (w.kahler_iff.mp hw)).realize
  obtain ⟨H₀,hg'⟩ := F.exists_reference h hY hg
  obtain ⟨B,_,hB⟩ := F.jet_data h hY hne
  obtain ⟨K,hk,hi,hku,hr,hflat⟩ := G.regular_at_order F.cover Ω H₀ hB hY hU hu hΦ
    ht hb hg' R p.covers τ hμ e
  let U₀ := interior K
  have hcl : closure U₀ ⊆ K := closure_minimal interior_subset hk.isClosed
  have hK := hk.of_isClosed_subset isClosed_closure hcl
  have hsub : U₀ \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (interior_subset.trans hku)
  obtain ⟨x,hx⟩ := support_nonempty A hne
  have hx' : ¬∀ᶠ z in 𝓝 x, z ∈ Y := by
    intro he'
    have hi' : x ∈ interior Y := mem_interior_iff_mem_nhds.mpr he'
    rw [show interior Y = ∅ from F.frames.empty_interior] at hi'
    exact hi'
  have h₁ := levels_nonempty hY.isClosed isOpen_interior hi (hs.continuousOn.mono hsub)
    ht hx hx'
  have h₂ := levels_compact hY.isClosed hU hs.continuousOn ht hk hi hku
  have hl : ∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (U₀ \ Y) s →
      let S := levelSet Φ (U₀ \ Y) s
      S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
        LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S := by
    filter_upwards [h₁,h₂,hflat] with s hns hcs hfs
    intro hreg
    have hlevel : CompactLeviFlatLevel (H n) Φ (U₀ \ Y) s := by
      refine ⟨hns,hcs,hreg,?_,hfs hreg⟩
      intro z hz
      exact slice_of_regular (isOpen_interior.sdiff hY.isClosed) (hs.mono hsub) hz (hreg z hz)
    exact ⟨hns,hcs,level_geometry h (isOpen_interior.sdiff hY.isClosed) (hs.mono hsub) hlevel⟩
  refine ⟨U₀,isOpen_interior,hi,hK,hcl.trans hku,?_,hl,
    basis_of_high_levels h hY.isClosed hU isOpen_interior hi hK (hcl.trans hku) ht hs hl⟩
  intro y hy
  rw [hessian_rank (hΦ.at_point (hU.sdiff hY.isClosed) (hsub hy))]
  exact hr y hy

end DivisorNeighborhoods.VersionSeven
