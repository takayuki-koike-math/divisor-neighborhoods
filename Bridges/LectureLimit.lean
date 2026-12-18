module

public import Bridges.LectureBoundary
public import Bridges.LectureVanishing
public import Bridges.RegularValues

/-!
# The two limiting processes in (4.17)

First identify the two limits with the same positive integral, allowing
infinite mass. Without the curvature estimate we make no assertion that
this number is zero. Under (4.5), vanishing holds at every positive
regular value and for every truncation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Lecture Kahler Filter Set MeasureTheory
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h)
    [T2Space X] [SigmaCompactSpace X] {Y U : Set X} {u : X → ℝ}

theorem common_limit_ANNS (ha : a.Kahler) (hn : 2 ≤ n) (hY : IsClosed Y)
    (hU : IsOpen U) (hne : (U \ Y).Nonempty) (hK : IsCompact (closure U)) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n u x).PosSemidef) →
    OuterZero u U Y → Tendsto u (punctured Y) atTop →
    let P := ↥(U \ Y)
    letI : SigmaCompactSpace P := domain_sigma (H n) (hU.sdiff hY)
    letI : MeasurableSpace P := borel P
    let p := (Subtype.val : P → X)
    let S := {t | RegularValue (H n) u (U \ Y) t}
    let f := fun x => ENNReal.ofReal (squareRatio a u (p x))
    (∃! ν : Measure P, VolumeLaw (p := p) a ν) ∧
    (atTop ⊓ 𝓟 S).NeBot ∧ (∀ᵐ t : ℝ, t ∈ S) ∧
    (∃ G : ℝ → ℂ, ∀ t ∈ S, 0 < t → HasFlux a p u t (G t)) ∧
    (∀ t ∈ S, 0 < t → ∃! F, HasFlux a p u t F) ∧
    Nonempty (Pieces A p n univ) ∧
    ∀ ν : Measure P, VolumeLaw (p := p) a ν →
      ∀ R : Pieces A p n univ, (∫⁻ x, f x ∂ν) = R.positiveSum a u ∧
        (∀ G : ℝ → ℂ, (∀ t ∈ S, 0 < t → HasFlux a p u t (G t)) →
          Tendsto (fun t => ENNReal.ofReal (G t).re) (atTop ⊓ 𝓟 S) (𝓝 (R.positiveSum a u))) ∧
        (∀ ψ : P → ℝ, Measurable ψ → ∀ χ, Mass.Cutoff χ →
          Tendsto (Mass.truncated ν f ψ χ) atTop (𝓝 (R.positiveSum a u))) := by
  let := h.charted
  let := h.complex ∞
  intro hs hps hz ht
  let P := ↥(U \ Y)
  let : SigmaCompactSpace P := domain_sigma (H n) (hU.sdiff hY)
  let : MeasurableSpace P := borel P
  let p := (Subtype.val : P → X)
  let S := {t | RegularValue (H n) u (U \ Y) t}
  let f := fun x => ENNReal.ofReal (squareRatio a u (p x))
  have : BorelSpace P := ⟨rfl⟩
  have : Nonempty P := hne.to_subtype
  have ho : Topology.IsOpenEmbedding p := (hU.sdiff hY).isOpenEmbedding_subtypeVal
  have hi : ∀ x, p x ∈ closure U := fun x => subset_closure x.property.1
  have hu := (psh_iff (hU.sdiff hY)).mpr ⟨hs,hps⟩
  have hr : Regular (H n) p u := fun x => hu.at_point (hU.sdiff hY) x.property
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff a).mp ha).realize
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  have hν (ν : Measure P) : VolumeLaw (p := p) a ν ↔ Ω.IsVolume p ν :=
    (volume_iff_law ho a ha (by omega) hK hi).symm.trans (volume_iff a Ω he)
  obtain ⟨⟨ν₀,h₀,huniq⟩,hflux⟩ := equation_4_3 Ω hn' hY hU hne hK hu hz ht
  have hreg := equation_4_3_ANNS a ha hn hY hU hne hK hs hps hz ht
  have hE (t : ℝ) (hm : t ∈ S) (ht' : 0 < t) := (hreg t ht' hm).1.exists
  choose! G hG using hE
  refine ⟨⟨ν₀,(hν _).mpr h₀,fun η hη => huniq η ((hν η).mp hη)⟩,
    regular_neBot (hU.sdiff hY) hs,almost_every_regular (hU.sdiff hY) hs,⟨G,hG⟩,
    fun t hm ht' => (hreg t ht' hm).1,pieces_exist (h := h) ho.continuous hK hi MeasurableSet.univ,?_⟩
  intro ν hv R
  have hm := (R.assemble ho a ha hn hK hi hv hr).1
  rw [setLIntegral_univ] at hm
  have hc := continuous_ratio ho a hn ((volume_iff_law ho a ha (by omega) hK hi).mpr hv) hr
  have hf : Measurable f := hc.measurable.ennreal_ofReal
  refine ⟨hm,?_,?_⟩
  · intro G hG
    rw [← hm]
    apply Mass.regular_tendsto (u := u ∘ p)
    intro t ht' hpt
    obtain ⟨_,_,hh⟩ := hflux ν ((hν ν).mp hv) t hpt ht'
    have eq := (hh (G t) ((flux_iff a Ω he).mp (hG t ht' hpt))).2.2.1
    refine eq.trans ?_
    exact setLIntegral_congr_fun (isOpen_lt (hs.continuousOn.comp_continuous ho.continuous
      (fun x => x.property)) continuous_const).measurableSet fun x _ =>
      congrArg ENNReal.ofReal (square_ratio a hn Ω he (hr x)).symm
  · intro ψ hψ χ hχ
    rw [← hm]
    exact Mass.truncated_tendsto hf hψ hχ

variable {J : Type} {W : J → Set X} {β : ℝ} {μ : ℕ}

theorem equation_4_17_ANNS (ha : a.Kahler) (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ Hμ : Reference L),
      ∀ (hY : IsCompact Y), Y.Nonempty → ∀ (hU : IsOpen U), Y ⊆ U → IsCompact (closure U) →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n u x).PosSemidef) →
      (∀ x ∈ U \ Y, 0 ≤ u x) → OuterZero u U Y → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, u y ≤ B * H₀.radius cover D y ^ (-β)) →
      β + 1 < (μ : ℝ) → estimates a Y (Hμ.weight cover D) (H₀.radius cover D) μ →
      Tendsto u (punctured Y) atTop →
      let P := ↥(U \ Y)
      letI : SigmaCompactSpace P := domain_sigma (H n) (hU.sdiff hY.isClosed)
      letI : MeasurableSpace P := borel P
      let p := (Subtype.val : P → X)
      let S := {t | RegularValue (H n) u (U \ Y) t}
      let f := fun x => ENNReal.ofReal (squareRatio a u (p x))
      let ψ := Hμ.weight cover D ∘ p
      (∃! ν : Measure P, VolumeLaw (p := p) a ν) ∧
      Nonempty (Pieces A p n univ) ∧
      (atTop ⊓ 𝓟 S).NeBot ∧ (∀ᵐ t : ℝ, t ∈ S) ∧
      (∀ t ∈ S, 0 < t → ∀ F, HasFlux a p u t F ↔ F = 0) ∧
      ∀ ν : Measure P, VolumeLaw (p := p) a ν →
        ∀ R : Pieces A p n univ,
          (∫⁻ x, f x ∂ν) = R.positiveSum a u ∧ R.positiveSum a u = 0 ∧
          (∀ G : ℝ → ℂ, (∀ t ∈ S, 0 < t → HasFlux a p u t (G t)) →
            Tendsto G (atTop ⊓ 𝓟 S) (𝓝 (Complex.ofReal (R.integralSum a u)))) ∧
          R.integralSum a u = 0 ∧
          (∀ χ, Mass.Cutoff χ → Mass.truncated ν f ψ χ = 0 ∧
            Tendsto (Mass.truncated ν f ψ χ) atTop (𝓝 (R.positiveSum a u))) := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ Hμ hY hne hU hy hK hs hp h₀ hz hb hg hμ hest ht
  let P := ↥(U \ Y)
  let : SigmaCompactSpace P := domain_sigma (H n) (hU.sdiff hY.isClosed)
  let : MeasurableSpace P := borel P
  let p := (Subtype.val : P → X)
  let S := {t | RegularValue (H n) u (U \ Y) t}
  let f := fun x => ENNReal.ofReal (squareRatio a u (p x))
  let ψ := Hμ.weight cover D ∘ p
  have : BorelSpace P := ⟨rfl⟩
  have hne' := D.puncture_nonempty cover hne hU hy
  have : Nonempty P := hne'.to_subtype
  have ho : Topology.IsOpenEmbedding p := (hU.sdiff hY.isClosed).isOpenEmbedding_subtypeVal
  have hi : ∀ x, p x ∈ closure U := fun x => subset_closure x.property.1
  have hu := (psh_iff (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have hr : Regular (H n) p u := fun x => hu.at_point (hU.sdiff hY.isClosed) x.property
  obtain ⟨hex,hnb,hae,_,_,hp',hl⟩ := common_limit_ANNS a ha hn hY.isClosed hU hne' hK hs hp hz ht
  obtain ⟨ν₀,hv⟩ := hex.exists
  have hm := (lemma_4_2_ANNS a ha hn cover D H₀ Hμ hY hne hU hy hK hs hp h₀ hz hb hg hμ hest).2
  have hf (t : ℝ) (hs' : t ∈ S) (ht' : 0 < t) (F : ℂ) : HasFlux a p u t F ↔ F = 0 := by
    obtain ⟨hex',⟨T⟩,hreg⟩ :=
      equation_4_3_ANNS a ha hn hY.isClosed hU hne' hK hs hp hz ht t ht' hs'
    have hzero (G : ℂ) (hG : HasFlux a p u t G) : G = 0 := by
      obtain ⟨hpos,_,hr'⟩ := hreg G hG
      obtain ⟨_,heq,hen⟩ := hr' T
      have he' := (T.assemble ho a ha hn hK hi hv hr).1
      have hle : ENNReal.ofReal G.re ≤ 0 := by
        rw [hen,← he']
        exact (setLIntegral_le_lintegral _ _).trans_eq (hm ν₀ hv).1
      apply Complex.ext
      · exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_bot_iff.mp hle)) hpos
      · rw [heq,Complex.ofReal_im,Complex.zero_im]
    refine ⟨hzero F,?_⟩
    obtain ⟨G,hG⟩ := hex'.exists
    intro he
    exact (he.trans (hzero G hG).symm).symm ▸ hG
  refine ⟨hex,hp',hnb,hae,hf,?_⟩
  intro ν hν R
  obtain ⟨hz',_,hi'⟩ := (lemma_4_2_charts a ha hn cover D H₀ Hμ hY hne hU hy hK hs hp
    h₀ hz hb hg hμ hest).2 R
  refine ⟨(hl ν hν R).1,hz',?_,hi',?_⟩
  · intro G hG
    rw [hi',Complex.ofReal_zero]
    apply tendsto_const_nhds.congr'
    exact eventually_inf_principal.mpr ((eventually_gt_atTop (0 : ℝ)).mono
      fun t ht' hr' => ((hf t hr' ht' _).mp (hG t hr' ht')).symm)
  · intro χ hχ
    have he : Mass.truncated ν f ψ χ = 0 := by
      funext s
      exact le_bot_iff.mp ((Mass.truncated_le hχ s).trans_eq (hm ν hν).1)
    rw [he,hz']
    exact ⟨rfl,tendsto_const_nhds⟩

end DivisorNeighborhoods.VersionSeven
