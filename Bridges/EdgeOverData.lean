module

public import Bridges.EdgeOverBound

/-!
# Stokes identities from metrics defined only near the closed domain

The metric is an ANNS smooth Hermitian metric on the actual pullback
of the Cartier line. No metric on the rest of X is required.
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


variable {O : TopologicalSpace.Opens X} {V : Set O} {v : O → ℝ}

theorem localForms_over (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (ho : IsOpen V) (hi : Shrink.inside O (supportOf A D) ⊆ V)
    (hK : IsCompact (closure V)) :
    let g := Atlas.open_pure h O
    letI := g.charted
    letI := g.complex ∞
    let P := (lineOver A D O).data
    letI := Native.group P
    letI := Native.normed P
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v (V \ Y) → OuterZero v V Y →
    let Z := ↥(V \ Y)
    letI : MeasurableSpace Z := borel Z
    letI : SigmaCompactSpace Z := domain_sigma_ANNS g (ho.sdiff (Shrink.compact hO hY).isClosed)
    let p : Z → O := Subtype.val
    Nonempty P.Metric ∧ (∃! ν : Measure Z, VolumeLaw (p := p) w.metric ν) ∧
    ∀ ν : Measure Z, VolumeLaw (p := p) w.metric ν →
      ∃ Ω : Kahler.Form (H n) O, Ω.sectionForm = toSection w ∧
        ∀ (m : P.Metric) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → Mass.Cutoff χ →
          let f := weightOver O hd m
          let C := fun x => matrix11 (chernAt g m x)
          HasLocalForms Ω p ν v (overMetric O m) (sectionOver hd O) χ ∧
          (∀ᶠ s in atTop, MatrixIntegrations ν (v ∘ p) (f ∘ p) χ s (w.metric.val ∘ p)
            (hessianMatrix n v ∘ p) (C ∘ p) (gradientMatrix n f ∘ p)) ∧
          ∀ (m₀ : P.Metric) (μ : ℕ) (β : ℝ),
            smallOver h hd w.metric m₀ m μ → Plurisubharmonic g v (V \ Y) →
            0 ≤ β → (∀ᶠ x in punctured Y, 0 ≤ v x) →
            (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, v x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
              RadiusBands (f ∘ p) (radiusOver O hd m₀ ∘ p) ∧
              UniformBands ν (v ∘ p) (f ∘ p) χ μ β (w.metric.val ∘ p)
                (hessianMatrix n v ∘ p) (C ∘ p) (gradientMatrix n f ∘ p) := by
  intro g
  let := g.charted
  let := g.complex ∞
  intro P
  let := Native.group P
  let := Native.normed P
  obtain ⟨b,hb⟩ := Native.bundle P
  intro Y hv hz
  let F := WeilFrames.choose A hd
  have hY' := Shrink.compact hO hY
  have ht := (F.localEquations h O).puncture_nonempty (F.localCover h O)
    (Shrink.nonempty hO (support_nonempty A hne)) ho hi
  have hr (y : O) (hx : y ∈ V \ Y) : SmoothAt (H n) v y :=
    Coordinates.smooth_pull (hv.contMDiffAt ((ho.sdiff hY'.isClosed).mem_nhds hx))
  obtain ⟨he,hl⟩ := geometric_localForms g w hw hn hY' ho hi hK ht (sectionOver hd O)
    (over_continuous h O hd) (over_zero O hd) hr (hz.compact (E := H n) hY'.isClosed ho hK)
  refine ⟨P.metric_exists_countable,he,?_⟩
  intro ν hν
  obtain ⟨Ω,hΩ,hf⟩ := hl ν hν
  refine ⟨Ω,hΩ,?_⟩
  intro m χ hc hχ f C
  have hs (x : O) (hx : x ∉ Y) := smooth_over h O hd m hx
  obtain ⟨d,h₁,h₂⟩ := hf (overMetric O m) hs χ hc hχ
  let p := (Subtype.val : ↥(V \ Y) → O)
  have e : hessianMatrix n f ∘ p = C ∘ p := by
    funext x
    change hessianMatrix n (weightOver O hd m) (p x) = matrix11 (chernAt g m (p x))
    rw [chern_over h O hd m x.property.2,ddcu,levi_matrix]
    rfl
  refine ⟨d,?_,?_⟩
  · rw [← e]
    exact h₁
  intro m₀ μ β hμ hp hβ hpos hg
  have he' := (smallOver_iff h O hd m w.metric m₀ hY hO).mp hμ
  have hps := (smooth_psh_iff g (ho.sdiff hY'.isClosed)).mpr ⟨hv,hp⟩
  obtain ⟨B,hB,hg'⟩ := hg
  rw [← e]
  exact h₂ (overMetric O m₀) μ β he' hps.semipos hβ ⟨B,hB,hpos.and hg'⟩

end DivisorNeighborhoods.VersionSeven
