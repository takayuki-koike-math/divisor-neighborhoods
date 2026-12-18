module

public import Bridges.CollarV7Mass
public import Bridges.ProofV7Prepared
public import Bridges.ThickCriterion

/-!
# The common local formulas and vanishing for the same metric

The atlas, volume law and relatively compact sets are chosen before Φ.
The reference metric for the growth bound may be any smooth Hermitian
metric on the pullback to O.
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


variable {L : Set O}

/-- The inequalities and mass equations apply to every positive order
allowed by the growth bound. -/
theorem localForms_and_mass (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hL : IsOpen L) (hi : Shrink.inside O (supportOf A D) ⊆ L) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let P := (lineOver A D O).data
    let Y := Shrink.inside O (supportOf A D)
    (∀ μ : ℕ, 0 < μ → Line.classThick A D (2*μ) ∈ Line.unitaryThickClasses h hd (2*μ) →
      ∃ m : P.Metric, Prepared h hd w.metric m μ) ∧
    Nonempty P.Metric ∧ (∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Mass.Cutoff χ) ∧
    ∃ (V T : Set O) (ho : IsOpen V), Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ L ∧
      IsCompact T ∧ Y ⊆ interior T ∧ T ⊆ V ∧ CommonDomain h hd w V ho hY hO ∧
      ∀ Φ : O → ℝ, ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (L \ Y) →
        ∃ b : ℝ, 0 < b ∧ ∀ c ≥ b, let v := Cutoff.truncate c ∘ Φ
          OuterZero v V Y ∧ (∀ x ∈ closure V, x ∉ interior T → ∀ᶠ z in 𝓝 x, v z = 0) ∧
          ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v (V \ Y) ∧
          FixedForms h hd w V ho hY hO v ∧
          (Plurisubharmonic g Φ (L \ Y) → Plurisubharmonic g v (V \ Y) ∧
            ∀ (m₀ m : P.Metric) (μ : ℕ) (β : ℝ), Prepared h hd w.metric m μ → 0 ≤ β →
              (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, Φ x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
              β + 1 ≤ (μ : ℝ) → MassConclusion g w.metric v V Y) := by
  intro g
  let := g.charted
  intro P Y
  obtain ⟨hm,hχ,V,T,ho,hy,hK,hl,hT,hsub,ht,dom,hall⟩ :=
    localForms_v7 h hd hne hn hO w hw hY hL hi
  refine ⟨fun _ hu => prepare_over h hd hne hY hu hO w.metric,
    hm,hχ,V,T,ho,hy,hK,hl,hT,hsub,ht,dom,?_⟩
  intro Φ hs
  obtain ⟨b,hb,hh⟩ := hall Φ hs
  refine ⟨b,hb,?_⟩
  intro c hc v
  obtain ⟨hz,hoff,hv,d,hp⟩ := hh c hc
  refine ⟨hz,hoff,hv,d,fun hp' => ⟨hp hp',?_⟩⟩
  rintro m₀ m μ β he hβ ⟨B,hB,hg⟩ hgap
  have hu := truncate_upper (hb.le.trans hc) hB.le (fun _ => Real.sqrt_nonneg _) hg
  exact FixedForms.mass h hd hne hn hw hy hK dom d (he.2.2.2 m₀).1 hv (hp hp') hβ
    ⟨B,hB,hu⟩ hgap

end DivisorNeighborhoods.VersionSeven
