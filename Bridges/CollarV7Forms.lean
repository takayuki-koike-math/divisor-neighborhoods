module

public import Bridges.CollarV7Read
public import Bridges.CollarV7Truncation

/-!
# LocalForms without prescribed domains, metrics or cutoffs

All forms are computed on the genuine pullback line on the Kähler open set.
Choose the subdomain, collar and model before the function. Only the lower
truncation threshold is selected after the function.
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

/-- A common domain before the lower cutoff. The input function may be
defined only on the Kähler neighborhood. This statement does not assume
a growth rate, plurisubharmonicity or a comparison on a thickening. -/
theorem localForms_v7 (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hL : IsOpen L) (hi : Shrink.inside O (supportOf A D) ⊆ L) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let P := (lineOver A D O).data
    let Y := Shrink.inside O (supportOf A D)
    Nonempty P.Metric ∧ (∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Mass.Cutoff χ) ∧
    ∃ (V T : Set O) (ho : IsOpen V), Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ L ∧
      IsCompact T ∧ Y ⊆ interior T ∧ T ⊆ V ∧ CommonDomain h hd w V ho hY hO ∧
      ∀ Φ : O → ℝ, ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (L \ Y) →
        ∃ b : ℝ, 0 < b ∧ ∀ c ≥ b, let v := Cutoff.truncate c ∘ Φ
          OuterZero v V Y ∧ (∀ x ∈ closure V, x ∉ interior T → ∀ᶠ z in 𝓝 x, v z = 0) ∧
          ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v (V \ Y) ∧
          FixedForms h hd w V ho hY hO v ∧
          (Plurisubharmonic g Φ (L \ Y) → Plurisubharmonic g v (V \ Y)) := by
  intro g
  let := g.charted
  intro P Y
  have hY' := Shrink.compact hO hY
  obtain ⟨χ,hχ,hc⟩ := Mass.exists_smooth_cutoff
  obtain ⟨V,T,ho,hy,hK,hl,hT,hsub,ht⟩ := fixed_collar g hY' hL hi
  have d := common_domain h hd hne hn hO w hw hY ho hy hK
  refine ⟨P.metric_exists_countable,⟨χ,hc,hχ⟩,V,T,ho,hy,hK,hl,hT,hsub,ht,d,?_⟩
  intro Φ hs
  obtain ⟨b,hb,hh⟩ := truncate_collar g hY' hL ho hK hl hsub ht hs
  refine ⟨b,hb,?_⟩
  intro c hc' v
  obtain ⟨hz,hoff,hv,hp⟩ := hh c hc'
  refine ⟨hz,hoff,hv,?_,hp⟩
  exact CommonDomain.read h hd d hy hK hv ⟨T,hT,ht,fun x hx hx' =>
    levi_of_zero (hoff x (subset_closure hx.1) (fun he => hx' (interior_subset he)))⟩

end DivisorNeighborhoods.VersionSeven
