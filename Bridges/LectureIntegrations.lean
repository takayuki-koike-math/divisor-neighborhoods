module

public import Bridges.LectureIntegrationSupport

/-!
# The three integrations in the proof of Lemma 4.2 on a punctured manifold

The measure is uniquely determined by the metric in the allowed charts.
The cutoff, the potential and the weight are ordinary functions. We need
neither a supplied differential calculus nor assumptions on its coefficients.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory Set Filter ComplexGeometry
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {u f : X → ℝ} {χ : ℝ → ℝ}
    [T2Space X] [SigmaCompactSpace X] {Y U : Set X}

/-- Signed versions of the integrations by parts of §4, with the integrals
expanded into traces. The initial support conditions and compactness for
the differentiated forms are consequences, not extra hypotheses. -/
theorem integrations_ANNS (ha : a.Kahler) (hn : 2 ≤ n) (hY : IsClosed Y)
    (hU : IsOpen U) (hsub : Y ⊆ U) (hne : (U \ Y).Nonempty) (hK : IsCompact (closure U))
    (hz : OuterZero u U Y) (hc : ContinuousOn f (closure U \ Y)) (ht : Tendsto f (punctured Y) atTop)
    (hχ : ContDiff ℝ ∞ χ) (hcut : Mass.Cutoff χ) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f (U \ Y) →
    let P := ↥(U \ Y)
    letI : MeasurableSpace P := borel P
    let p := (Subtype.val : P → X)
    (∃! ν : Measure P, VolumeLaw (p := p) a ν) ∧
    ∀ ν : Measure P, VolumeLaw (p := p) a ν →
      ∀ᶠ s in atTop, MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s
        (a.val ∘ p) (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  let := h.charted
  let := h.complex ∞
  intro hu hf
  let P := ↥(U \ Y)
  let : MeasurableSpace P := borel P
  let p := (Subtype.val : P → X)
  have : BorelSpace P := ⟨rfl⟩
  have : Nonempty P := hne.to_subtype
  have : SigmaCompactSpace P := VersionSeven.domain_sigma (H n) (hU.sdiff hY)
  have hp : Topology.IsOpenEmbedding p := (hU.sdiff hY).isOpenEmbedding_subtypeVal
  have hi : ∀ x, p x ∈ closure U := fun x => subset_closure x.property.1
  have hr : Regular (H n) p u := fun x =>
    Coordinates.smooth_pull (hu.contMDiffAt ((hU.sdiff hY).mem_nhds x.property))
  have hr' : Regular (H n) p f := fun x =>
    Coordinates.smooth_pull (hf.contMDiffAt ((hU.sdiff hY).mem_nhds x.property))
  obtain ⟨Ω,he⟩ := ((kahler_iff a).mp ha).realize
  have hn' : 1 ≤ n := by omega
  constructor
  · obtain ⟨ν,hν⟩ := Ω.exists_volume (by rw [dimension]; exact hn') hp hK hi
    have hv : IsVolume a p ν := ⟨Ω,he,hν⟩
    exact ⟨ν,(volume_iff_law hp a ha hn' hK hi).mp hv,fun ρ hρ =>
      coordinate_unique hp a hn' hv (tests_of_law hp a hρ)⟩
  intro ν hν
  obtain ⟨hfin,_,r,hd,I,cs,im,c,C,dom,hv⟩ := (volume_iff a Ω he).mp
    ((volume_iff_law hp a ha hn' hK hi).mpr hν)
  let b : H n ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (H n)
  have hd' : 2 * Fintype.card (Fin n) = r+1 := by rw [Fintype.card_fin, ← hd, dimension]
  let m := dom.model (b := b) C hp.continuous Ω.isKahler hd' hv
  filter_upwards [integration_support (h := h) hY hU hsub hK hz hc ht] with s hs
  obtain ⟨S,hS,hoff,hband⟩ := hs
  have t := model_integrations m hn hr hr' hχ hcut hS hoff hband
  simp_rw [fun y => metric_covariant a y Ω he] at t
  exact t

end DivisorNeighborhoods.Lecture
