module

public import Bridges.EdgeRestriction

/-!
# Kähler background only near the support

The Wirtinger derivatives are read in the original coordinates on X, the
line and the section are actual pullbacks, and the integration takes place
on a relatively compact part of the Kähler neighborhood.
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


open scoped Lecture.Native
variable {O : TopologicalSpace.Opens X}

/-- On one neighborhood V of the support compactly contained in O. -/
def ChernDataOn (w : Fundamental.PositiveForm (Atlas.open_pure h O))
    (V : Set X) (u : X → ℝ) (hV : IsOpen V) (hY : IsCompact (supportOf A D))
    (hO : supportOf A D ⊆ O) (hd : Weil.Effective D) : Prop :=
  letI := h.charted
  let g := Atlas.open_pure h O
  letI := g.charted
  letI := g.complex ∞
  letI := Native.group (line A D).data
  letI := Native.normed (line A D).data
  let Y := supportOf A D
  let Z := ↥(Shrink.inside O V \ Shrink.inside O Y)
  letI : MeasurableSpace Z := borel Z
  letI : SigmaCompactSpace Z := domain_sigma_ANNS g
    ((hV.preimage continuous_subtypeVal).sdiff (Shrink.compact hO hY).isClosed)
  let p : Z → O := Subtype.val
  let q : Z → X := Subtype.val ∘ p
  (∃! ν : Measure Z, VolumeLaw (p := p) w.metric ν) ∧
    ∀ ν : Measure Z, VolumeLaw (p := p) w.metric ν →
      ∃ Ω : Kahler.Form (H n) O, Ω.sectionForm = toSection w ∧
        ∀ (m : (line A D).data.Metric) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → Mass.Cutoff χ →
          let f := logNorm hd m
          HasLocalForms Ω p ν (u ∘ Subtype.val) (metricOn O m) (canonicalOn hd O) χ ∧
          (∀ᶠ s in atTop, MatrixIntegrations ν (u ∘ q) (f ∘ q) χ s (w.metric.val ∘ p)
            (hessianMatrix n u ∘ q) (chernMatrix h m ∘ q) (gradientMatrix n f ∘ q)) ∧
          ∀ (m₀ : (line A D).data.Metric) (μ : ℕ) (β : ℝ),
            smallOn h hd w.metric m₀ m μ → Plurisubharmonic h u (V \ Y) →
            0 ≤ β → (∀ᶠ x in punctured Y, 0 ≤ u x) → WeilPower A D u β →
              RadiusBands (f ∘ q) (sectionRadius hd m₀ ∘ q) ∧
              UniformBands ν (u ∘ q) (f ∘ q) χ μ β (w.metric.val ∘ p)
                (hessianMatrix n u ∘ q) (chernMatrix h m ∘ q) (gradientMatrix n f ∘ q)

theorem chern_on_open (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U)
    (hK : IsCompact (closure U)) (huO : closure U ⊆ O) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    (∃ T : Set X, IsCompact T ∧ T ⊆ U ∧ ∀ x ∈ U \ Y, x ∉ T → levi (H n) u x = 0) →
      ChernDataOn h w U u hU hY hO hd := by
  let := h.charted
  let := h.complex ∞
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  let := Native.group (line A D).data
  let := Native.normed (line A D).data
  obtain ⟨b,hb⟩ := bundle_on O A D
  intro Y hu hT
  let F := WeilFrames.choose A hd
  have hY' := Shrink.compact hO hY
  have ho : IsOpen (Shrink.inside O U) := hU.preimage continuous_subtypeVal
  have hi : Shrink.inside O Y ⊆ Shrink.inside O U := fun _ hx => hy hx
  have hc : IsCompact (closure (Shrink.inside O U)) :=
    (Shrink.compact huO hK).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hx => subset_closure hx) (isClosed_closure.preimage continuous_subtypeVal))
  have hne' : (Shrink.inside O U \ Shrink.inside O Y).Nonempty := by
    obtain ⟨x,hx⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) hU hy
    exact ⟨⟨x,huO (subset_closure hx.1)⟩,hx⟩
  have hr (x : X) (hx : x ∈ U \ Y) : SmoothAt (H n) u x :=
    Coordinates.smooth_pull (hu.contMDiffAt ((hU.sdiff hY.isClosed).mem_nhds hx))
  have hr' (x : O) (hx : x ∈ Shrink.inside O U \ Shrink.inside O Y) :
      SmoothAt (H n) (u ∘ Subtype.val) x := (Native.open_jet h u x).1.mpr (hr x.val hx)
  obtain ⟨T,hT,hsub,hl⟩ := hT
  have ht := Shrink.compact (hsub.trans (subset_closure.trans huO)) hT
  obtain ⟨he,hd'⟩ := geometric_localForms g w hw hn hY' ho hi hc hne' (canonicalOn hd O)
    (WeilFrames.continuous_on hd O) (zero_on hd O) hr'
    ⟨Shrink.inside O T,ht,fun _ hx => hsub hx,fun x hx hxt =>
      (Native.open_jet h u x).2.2.trans (hl x.val hx hxt)⟩
  refine ⟨he,?_⟩
  intro ν hν
  obtain ⟨Ω,hΩ,hf⟩ := hd' ν hν
  refine ⟨Ω,hΩ,?_⟩
  intro m χ hχ hχ' f
  obtain ⟨d,hi',hall⟩ := hf (metricOn O m) (regular_on h hd O m) χ hχ hχ'
  let Z := ↥(Shrink.inside O U \ Shrink.inside O Y)
  let p : Z → O := Subtype.val
  let q : Z → X := Subtype.val ∘ p
  have e₁ : hessianMatrix n (u ∘ Subtype.val) ∘ p = hessianMatrix n u ∘ q :=
    funext fun z => (Native.open_matrices h u (p z) (hr _ z.property)).1
  have e₂ : hessianMatrix n (f ∘ Subtype.val) ∘ p = chernMatrix h m ∘ q :=
    funext fun z => (Native.open_matrices h f (p z) (weight_regular h m hd z.property.2)).1.trans
      (hessian_chern h hd m z.property.2)
  have e₃ : gradientMatrix n (f ∘ Subtype.val) ∘ p = gradientMatrix n f ∘ q :=
    funext fun z => (Native.open_matrices h f (p z) (weight_regular h m hd z.property.2)).2
  refine ⟨d,?_,?_⟩
  · rw [← e₁,← e₂,← e₃]
    exact hi'
  intro m₀ μ β hμ hp hβ hpos hg
  have hem := (F.smallOn_iff h m₀ m w.metric hY hO).mp hμ
  have hps := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hu,hp⟩
  obtain ⟨B,hB,hg'⟩ := (canonical_power h hd hY m₀).mp hg
  have hgg := hpos.and hg'
  rw [← Shrink.map_punctured hO,eventually_map] at hgg
  rw [← e₁,← e₂,← e₃]
  refine hall (metricOn O m₀) μ β hem ?_ hβ ⟨B,hB,hgg⟩
  intro x hx v
  rw [(Native.open_jet h u x).2.2]
  exact hps.semipos x.val hx v

end DivisorNeighborhoods.VersionSeven
