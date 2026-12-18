module

public import Bridges.EdgeOuter

/-!
# Two pointwise equations throughout the domain of Lemma 4.2

For the original zero collar, the argument works with every lower
truncation, independently of the value of the potential on the inside.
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

theorem rigidity_over (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (ho : IsOpen V) (hi : Shrink.inside O (supportOf A D) ⊆ V)
    (hK : IsCompact (closure V)) (m₀ m : (lineOver A D O).data.Metric)
    (he : smallOver h hd w.metric m₀ m μ) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v (V \ Y) →
    Plurisubharmonic g v (V \ Y) → OuterZero v V Y → 0 ≤ β →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, v x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
    β + 1 ≤ (μ : ℝ) → MassConclusion g w.metric v V Y ∧
      (∀ c : ℝ, MassConclusion g w.metric (Cutoff.truncate c ∘ v) V Y) ∧
      ∀ x ∈ V \ Y, LeviConstraint n v x ∧
        (diff (H n) v x ≠ 0 → ∃! r : ℝ, 0 ≤ r ∧
          levi (H n) v x = (r : ℂ) • radialForm (diff (H n) v x)) ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → ∀ j : ℕ, 2 ≤ j → ddcu n (φ ∘ v) x ^ j = 0 := by
  intro g
  let := g.charted
  let := g.complex ∞
  intro Y hs hp hz hb hg hgap
  have hY' := Shrink.compact hO hY
  have hV := ho.sdiff hY'.isClosed
  have hv := (smooth_psh_iff g hV).mpr ⟨hs,hp⟩
  have houter := (outer_iff g hV hs).mpr (hz.levi hY'.isClosed ho hK)
  refine ⟨lemma_4_2_over h hd hne hn hO w hw hY ho hi hK m₀ m he hs hp houter hb hg hgap,?_⟩
  have hcuts (c : ℝ) : MassConclusion g w.metric (Cutoff.truncate c ∘ v) V Y := by
    have hcut := truncate_psh hY' ho hv c
    obtain ⟨hc,hp'⟩ := (smooth_psh_iff g hV).mp hcut
    have hout := (outer_iff g hV hc).mpr (hz.truncate_levi hY'.isClosed ho hK c)
    refine lemma_4_2_over h hd hne hn hO w hw hY ho hi hK m₀ m he hc hp' hout hb ?_ hgap
    let F := WeilFrames.choose A hd
    let L := F.openLineCharts h O
    let R₀ := L.reference m₀
    rw [show radiusOver O hd m₀ = _ from F.radius_local h O m₀] at hg ⊢
    obtain ⟨B,hB,hg'⟩ := R₀.upper_truncations (F.localCover h O) (F.localEquations h O) hb hg c
    exact ⟨B,hB,hg'.mono fun _ h => h.2⟩
  refine ⟨hcuts,?_⟩
  intro x hx
  have hf := hv.at_point hV hx
  have he' : LeviConstraint n v x := by
    apply (constraint_iff_truncations hf).mpr
    intro c
    obtain ⟨⟨ν,hν,_⟩,hm⟩ := hcuts c
    exact (((hm ν hν).2.2.2 x hx).2.2 2 le_rfl).1
  refine ⟨he',?_,?_⟩
  · exact (regularFlat_iff hf (hv.semipos x hx)).mp
      ((constraint_iff_flat hf (hv.semipos x hx)).mp he').2
  intro φ hφ j hj
  exact pow_eq_zero_of_le hj (he'.comp hf hφ)

end DivisorNeighborhoods.VersionSeven
