module

public import Bridges.OpenLength
public import Bridges.OpenBundle
public import Bridges.Equation417
public import Bridges.DNFS
public import Bridges.LectureCutoff
public import Bridges.Superlevels

/-!
# One metric and one truncation under the bounds of (4.5)

Use the same measure for the interior mass and the boundary formula.
The dependence on the extension of the comparison sheaf has ended by
this step. The resulting neighborhood is itself a superlevel with the
support adjoined.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Shrink
open Filter Set Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open VersionSeven MeasureTheory ANNS.ChapterIII.ComplexTangent
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [IsManifold 𝓘(ℂ,H n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {Y U : Set M} {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := H n) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) {μ : ℕ}
    {u Φ : M → ℝ} {β : ℝ}

theorem vanish (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y)) (h₀ : ∀ z ∈ U \ Y, 0 ≤ u z) (hz : OuterZero u U Y)
    (ht : Tendsto u (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      u y ≤ B * H₀.radius cover D y ^ (-β))
    (hμ : β + 1 < (μ : ℝ))
    (he : derivativeBounds Ω.toBackground Y (Hμ.weight cover D) (H₀.radius cover D) μ) :
    (∀ z ∈ U \ Y, complexRank (H n) u z ≤ 1) ∧
    ∀ t : ℝ, 0 < t → RegularValue (H n) u (U \ Y) t →
      ∀ z ∈ levelSet u (U \ Y) t, TangentialZero (H n) u z := by
  let X := ↥(U \ Y)
  let : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
  let : MeasurableSpace X := borel X
  let p : X → M := Subtype.val
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [Lecture.dimension]; exact hn
  have hs := D.small_of_bounds cover Ω.toBackground H₀ Hμ hU hy hK he
  obtain ⟨⟨ν,hν,_⟩,hm⟩ :=
    VersionSeven.lemma_4_2 cover Ω D H₀ Hμ hn' hY hne hU hy hK hu h₀ hz hb hg hμ hs
  have hz' := hm ν hν
  refine ⟨fun z h => hz'.rank ⟨z,h⟩,?_⟩
  have hF := ((equation_4_17 cover Ω D H₀ Hμ hn' hY hne hU hy hK hu h₀ hz hb hg
    hμ hs ht).2 ν hν).2.1
  intro t hpt hr z hz'
  have hf := (hF t hr hpt).1
  have hreg : Regular (H n) p u := fun x => hu.at_point (hU.sdiff hY.isClosed) x.property
  exact hf.flat continuous_subtypeVal hn' hreg (fun x => hu.semipos _ x.property)
    (fun x hx => hr _ ⟨x.property,hx⟩) ⟨z,hz'.1⟩ hz'.2

omit [T2Space M] [SigmaCompactSpace M] in
theorem truncate_tendsto (ht : Tendsto Φ (punctured Y) atTop) (c : ℝ) :
    Tendsto (Cutoff.truncate c ∘ Φ) (punctured Y) atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (c+1)),
    ht.eventually (eventually_ge_atTop (b + Cutoff.offset c))] with x hx hxb
  rw [Function.comp_apply,Cutoff.truncate_affine hx]
  exact le_sub_iff_add_le.mpr hxb

/-- A single truncation gives the bound near the support and tangential
vanishing on every high regular level of the original function. -/
theorem near_of_bounds (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U)
    (hΦ : SmoothPsh (H n) Φ (U \ Y)) (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H₀.radius cover D y ^ (-β))
    (hμ : β + 1 < (μ : ℝ))
    (he : derivativeBounds Ω.toBackground Y (Hμ.weight cover D) (H₀.radius cover D) μ) :
    ∃ W : Set M, IsOpen W ∧ Y ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      (∀ z ∈ W \ Y, complexRank (H n) Φ z ≤ 1) ∧
      ∀ᶠ t : ℝ in atTop, RegularValue (H n) Φ (W \ Y) t →
        ∀ z ∈ levelSet Φ (W \ Y) t, TangentialZero (H n) Φ z := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  have hcont := hΦ.smooth.continuousOn
  obtain ⟨V,ho,hi,hK,hsub,c,hc,hz⟩ := Lecture.choose_level hY hU hy hcont
  have hsub' : V \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (subset_closure.trans hsub)
  let u := Cutoff.truncate c ∘ Φ
  have hu : SmoothPsh (H n) u (V \ Y) :=
    ⟨(Cutoff.smooth_truncate c).contMDiff.comp_contMDiffOn (hΦ.smooth.mono hsub'),
      fun x hx => (hΦ.at_point (hU.sdiff hY.isClosed) (hsub' hx)).truncate_pos
        (hΦ.semipos x (hsub' hx)) c⟩
  obtain ⟨B,hB,hb'⟩ := hg
  have hg' : ∀ᶠ y in punctured Y, u y ≤ B * H₀.radius cover D y ^ (-β) := by
    filter_upwards [hb',ht.eventually (eventually_ge_atTop c)] with y hy' hcy
    exact (Cutoff.truncate_le_sub hcy).trans ((sub_le_self _ hc.le).trans hy')
  obtain ⟨hr,hflat⟩ := vanish cover Ω D H₀ Hμ hn hY hne ho hi hK hu
    (fun _ _ => Cutoff.truncate_nonneg _ _) hz (truncate_tendsto ht c) hb ⟨B,hB,hg'⟩ hμ he
  obtain ⟨b,hb₀,hb₁⟩ := ((high_closure_subset hU hY.isClosed hcont hK hsub
    (ho.mem_nhdsSet.mpr hi)).and (eventually_gt_atTop (c+1))).exists
  let W := superlevel Φ V Y b
  have hW := open_superlevel ho hY.isClosed (hcont.mono hsub') ht b
  have hw : W ⊆ V := fun _ hx => hx.1
  have hf (x : M) (hx : x ∈ V \ Y) := hΦ.at_point (hU.sdiff hY.isClosed) (hsub' hx)
  refine ⟨W,hW,subset_superlevel hi,hK.of_isClosed_subset isClosed_closure (hb₀.trans subset_closure),
    hb₀.trans (subset_closure.trans hsub),?_,?_⟩
  · intro x hx
    have hx' : x ∈ V \ Y := ⟨hw hx.1,hx.2⟩
    have hl : c+1 < Φ x := hb₁.trans (hx.1.2.resolve_left hx.2)
    have h := hr x hx'
    unfold complexRank leviMatrix u at h
    rw [(hf x hx').truncate_eq hl] at h
    exact h
  filter_upwards [eventually_gt_atTop b] with s hs
  intro hreg x hx
  have hs' := hb₁.trans hs
  let t := s - Cutoff.offset c
  have ht' : 0 < t := sub_pos.mpr ((Cutoff.offset_bounds c).2.trans_lt hs')
  have hr' : RegularValue (H n) u (V \ Y) t := by
    intro z hz'
    have eq : Φ z = s := (Boundary.truncate_level hs').mp hz'.2
    unfold u
    rw [Boundary.diff_affine (hf z hz'.1) (eq.symm ▸ hs')]
    exact hreg z ⟨⟨⟨hz'.1.1,Or.inr (eq.symm ▸ hs)⟩,hz'.1.2⟩,eq⟩
  have hx' : x ∈ V \ Y := ⟨hw hx.1.1,hx.1.2⟩
  have hl : c+1 < Φ x := hx.2.symm ▸ hs'
  have hf' := hflat t ht' hr' x ⟨hx',(Boundary.truncate_level hs').mpr hx.2⟩
  unfold TangentialZero u at hf'
  rwa [Boundary.diff_affine (hf x hx') hl,(hf x hx').truncate_eq hl] at hf'

end DivisorNeighborhoods.Shrink
