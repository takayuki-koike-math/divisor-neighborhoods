module

public import Bridges.EdgeGeneral

/-!
# LocalForms on the ANNS divisor bundle

For one Kähler form and its unique volume, all the test levels work with
the global section, every smooth Hermitian metric and every cutoff. The
Chern matrix is used directly in the Stokes identities and band estimates.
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


/-- The original LocalForms witnesses and the signed identities for the
same measure, all in terms of the actual Cartier line. -/
def ChernData (w : Fundamental.PositiveForm h) (U : Set X) (u : X → ℝ)
    (hU : IsOpen U) (hY : IsCompact (supportOf A D)) (hd : Weil.Effective D) : Prop :=
  letI := h.charted
  letI := h.complex ∞
  letI := Native.group (line A D).data
  letI := Native.normed (line A D).data
  let Y := supportOf A D
  let Z := ↥(U \ Y)
  letI : MeasurableSpace Z := borel Z
  letI : SigmaCompactSpace Z := domain_sigma_ANNS h (hU.sdiff hY.isClosed)
  let p : Z → X := Subtype.val
  (∃! ν : Measure Z, VolumeLaw (p := p) w.metric ν) ∧
    ∀ ν : Measure Z, VolumeLaw (p := p) w.metric ν →
      ∃ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection w ∧
        ∀ (m : (line A D).data.Metric) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → Mass.Cutoff χ →
          let f := logNorm hd m
          HasLocalForms Ω p ν u (fiberMetric m) (canonicalAt A hd) χ ∧
          (∀ᶠ s in atTop, MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s (w.metric.val ∘ p)
            (hessianMatrix n u ∘ p) (chernMatrix h m ∘ p) (gradientMatrix n f ∘ p)) ∧
          ∀ (m₀ : (line A D).data.Metric) (μ : ℕ) (β : ℝ),
            smallChern h hd w.metric m₀ m μ → Plurisubharmonic h u (U \ Y) →
            0 ≤ β → (∀ᶠ x in punctured Y, 0 ≤ u x) → WeilPower A D u β →
              RadiusBands (f ∘ p) (sectionRadius hd m₀ ∘ p) ∧
              UniformBands ν (u ∘ p) (f ∘ p) χ μ β (w.metric.val ∘ p)
                (hessianMatrix n u ∘ p) (chernMatrix h m ∘ p) (gradientMatrix n f ∘ p)

theorem chern_on_domain (hne : D ≠ 0) (hn : 2 ≤ n)
    (w : Fundamental.PositiveForm h) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U)
    (hK : IsCompact (closure U)) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    (∃ T : Set X, IsCompact T ∧ T ⊆ U ∧ ∀ x ∈ U \ Y, x ∉ T → levi (H n) u x = 0) →
      ChernData h w U u hU hY hd := by
  let := h.charted
  let := h.complex ∞
  let := Native.group (line A D).data
  let := Native.normed (line A D).data
  obtain ⟨b,hb⟩ := Native.bundle (line A D).data
  intro Y hu hT
  let F := WeilFrames.choose A hd
  have ht := (F.frames.equations h).puncture_nonempty F.cover (support_nonempty A hne) hU hy
  have hr (y : X) (hx : y ∈ U \ Y) : SmoothAt (H n) u y :=
    Coordinates.smooth_pull (hu.contMDiffAt ((hU.sdiff hY.isClosed).mem_nhds hx))
  obtain ⟨he,hl⟩ := geometric_localForms h w hw hn hY hU hy hK ht (canonicalAt A hd)
    (canonical_continuous A hd) (WeilFrames.support_eq A hd) hr hT
  refine ⟨he,?_⟩
  intro ν hν
  obtain ⟨Ω,hΩ,hf⟩ := hl ν hν
  refine ⟨Ω,hΩ,?_⟩
  intro m χ hc hχ f
  have hs (x : X) (hx : x ∉ Y) := weight_regular h m hd hx
  obtain ⟨d,hi,hu'⟩ := hf (fiberMetric m) hs χ hc hχ
  let p := (Subtype.val : ↥(U \ Y) → X)
  have e : hessianMatrix n f ∘ p = chernMatrix h m ∘ p :=
    funext fun x => hessian_chern h hd m x.property.2
  refine ⟨d,?_,?_⟩
  · rw [← e]
    exact hi
  intro m₀ μ β hμ hp hβ hpos hg
  have he' : Ω.sectionForm = toSection w.metric.form :=
    hΩ.trans (congrArg toSection (Fundamental.remark_2_6 h |>.apply_symm_apply w).symm)
  have hc' := (F.smallChern_iff h m₀ m w.metric Ω he').mp hμ
  have hh := (Reference.estimates_iff_curvature F.cover Ω.toBackground (F.frames.equations h)
    ((F.lineCharts h).reference m₀) ((F.lineCharts h).reference m) hY).mpr hc'
  rw [← F.log_reference h m,← F.section_radius_reference h m₀] at hh
  have he'' := (estimates_iff w.metric Ω he' hs).mpr hh
  have hps := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hu,hp⟩
  obtain ⟨B,hB,hg'⟩ := (canonical_power h hd hY m₀).mp hg
  rw [← e]
  exact hu' (fiberMetric m₀) μ β he'' hps.semipos hβ ⟨B,hB,hpos.and hg'⟩

end DivisorNeighborhoods.VersionSeven
