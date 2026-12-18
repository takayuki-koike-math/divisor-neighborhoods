module

public import Bridges.EdgeOpenMass

/-!
# Local forms and rank near the divisor

The order hypothesis is needed only for the limiting argument. A common
domain works for all the metrics and every high truncation.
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


/-- A Kähler neighborhood of the support suffices for the full geometric
realization. No choice of metric or growth exponent is made in choosing V. -/
theorem localForms_near (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Nonempty (line A D).data.Metric ∧
    ∃ (V : Set X) (ho : IsOpen V), Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∩ O ∧
      ∀ᶠ c : ℝ in atTop, 0 < c ∧
        let u := Cutoff.truncate c ∘ Φ
        OuterZero u V Y ∧ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (V \ Y) ∧
        ChernDataOn h w V u ho hY hO hd ∧
        (Plurisubharmonic h Φ (U \ Y) → Plurisubharmonic h u (V \ Y)) ∧
        (∀ β : ℝ, WeilPower A D Φ β → WeilPower A D u β) := by
  let := h.charted
  intro Y hs
  have ht : (U ∩ O : Set X) \ Y ⊆ U \ Y := sdiff_subset_sdiff_left inter_subset_left
  obtain ⟨V,ho,hi,hc,hsub,he⟩ := truncation_tail h hY (hU.inter O.isOpen)
    (subset_inter hy hO) (hs.mono ht)
  refine ⟨(line A D).data.metric_exists_countable,V,ho,hi,hc,hsub,?_⟩
  filter_upwards [he] with c hh
  obtain ⟨hc',hz,hu,hp,hg⟩ := hh
  refine ⟨hc',hz,hu,chern_on_open h hd hne hn hO w hw hY ho hi hc
    (hsub.trans inter_subset_right) hu (hz.compact (E := H n) hY.isClosed ho hc),?_,hg⟩
  intro hp₀
  apply hp
  exact fun hD γ hγ hm => hp₀ hD γ hγ (hm.mono_right ht)

omit [T2Space X] [SecondCountableTopology X] in
theorem rank_restrict (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    SmoothAt (H n) u x.val →
    (complexHessian n (u ∘ Subtype.val) x).rank = (complexHessian n u x.val).rank := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  intro hs
  obtain ⟨hr,_,hl⟩ := Native.open_jet h u x
  rw [hessian_rank (hr.mpr hs),hessian_rank hs]
  unfold complexRank leviMatrix
  rw [hl]

omit [T2Space X] [SecondCountableTopology X] in
/-- The conclusion on X, in the coordinates of the original paper. -/
theorem rank_of_mass (hY : IsClosed Y) (hU : IsOpen U) (huO : U ⊆ O)
    {a : Fundamental.Metric (Atlas.open_pure h O)}
    (hm : MassConclusion (Atlas.open_pure h O) a (u ∘ Subtype.val)
      (Shrink.inside O U) (Shrink.inside O Y)) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
      ∀ x ∈ U \ Y, (complexHessian n u x).rank ≤ 1 := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  intro hs x hx
  obtain ⟨⟨ν,hν,_⟩,hh⟩ := hm
  let y : O := ⟨x,huO hx.1⟩
  have hf : SmoothAt (H n) u x :=
    Coordinates.smooth_pull (hs.contMDiffAt ((hU.sdiff hY).mem_nhds hx))
  exact (rank_restrict h y hf).symm.trans_le (((hh ν hν).2.2.2 y hx).2.1)

end DivisorNeighborhoods.VersionSeven
