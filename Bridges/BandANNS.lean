module

public import Bridges.BandDomain

/-!
# LocalForms from the geometric data at the start of §4

For a smooth function given on any punctured neighborhood, the
truncation, its domain and the unique Kähler measure are fixed before
choosing the auxiliary metric or cutoff. The output applies to every
choice of those two objects.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven

open Lecture Filter Set Kahler MeasureTheory Ueda
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {A : ComplexGeometry.Atlas M} {h : A.Pure n} {U : Set M} {Φ : M → ℝ}
    {D : Weil.Divisor A.object}

omit [T2Space M] in
theorem domain_sigma_ANNS (h : A.Pure n) (ho : IsOpen U) : SigmaCompactSpace U := by
  let := h.charted
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  have : SigmaCompactSpace M := inferInstance
  exact domain_sigma (H n) ho

/-- Geometric entry point for the local calculations, with no chosen
integration atlas, metric estimates, flat data or growth condition. -/
theorem localForms_ANNS (w : Fundamental.PositiveForm h) (hw : w.Kahler) (hn : 2 ≤ n)
    (hd : Weil.Effective D) (hne : D ≠ 0) (hY : IsCompact (supportOf A D))
    (hU : IsOpen U) (hy : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    let F := WeilFrames.choose A hd
    let L := F.frames.bundle h
    Nonempty (Reference L) ∧
    ∃ (V : Set M) (ho : IsOpen V), Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∃ c : ℝ, 0 < c ∧
        let u := Cutoff.truncate c ∘ Φ
        let X := ↥(V \ Y)
        letI : MeasurableSpace X := borel X
        letI : SigmaCompactSpace X := domain_sigma_ANNS h (ho.sdiff hY.isClosed)
        let p : X → M := Subtype.val
        OuterZero u V Y ∧
        (∃! ν : Measure X, VolumeLaw (p := p) w.metric ν) ∧
        ∀ ν : Measure X, VolumeLaw (p := p) w.metric ν →
          ∃ Ω : Kahler.Form (H n) M, Ω.sectionForm = toSection w ∧
            ∀ (Hμ : Reference L) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → Mass.Cutoff χ →
              let G := F.frames.equations h
              let f := Hμ.weight F.cover G
              HasLocalForms Ω p ν u (Hμ.metric F.cover) (G.sectionD F.cover) χ ∧
              ∀ᶠ s in atTop, MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s (w.metric.val ∘ p)
                (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  have : SigmaCompactSpace M := inferInstance
  intro Y hs F L
  obtain ⟨V,ho,hi,hK,hv,c,hc,hz⟩ := choose_level hY hU hy hs.continuousOn
  have hsub : V \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (subset_closure.trans hv)
  have hu := (Cutoff.smooth_truncate c).contMDiff.comp_contMDiffOn (hs.mono hsub)
  obtain ⟨he,hf⟩ := localForms_on_domain w.metric (w.kahler_iff.mp hw) hn hY
    (support_nonempty A hne) ho hi hK hz hu F.cover (F.frames.equations h)
  refine ⟨L.exists_reference F.cover,V,ho,hi,hK,hv,c,hc,hz,he,?_⟩
  intro ν hν
  obtain ⟨Ω,hΩ,hr⟩ := hf ν hν
  have ha : w.metric.form = w := (Fundamental.remark_2_6 h).apply_symm_apply _
  exact ⟨Ω,hΩ.trans (congrArg toSection ha),hr⟩

end DivisorNeighborhoods.VersionSeven
