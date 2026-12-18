module

public import Bridges.ThickGluing

/-!
# The two exterior equations on superlevel sets

Both equations hold with a uniform threshold. The intrinsic
proportionality assertion is restricted to regular points.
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

/-- Directly from the class on the divisor thickening, with a common
neighborhood and threshold chosen before the order or exponent. -/
theorem radial_above_of_thick (hne : D ≠ 0) (hn : 2 ≤ n)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) → Plurisubharmonic h Φ (U \ Y) →
    ∃ (V : Set X) (C : ℝ), IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∀ (μ : ℕ) (β : ℝ), 0 ≤ β → WeilPower A D Φ β → β + 1 ≤ (μ : ℝ) →
        Line.classThick A D (2*μ) ∈ Line.unitaryThickClasses h hd (2*μ) →
        ∀ x ∈ V \ Y, C < Φ x → LeviConstraint n Φ x ∧
          (diff (H n) Φ x ≠ 0 → ∃! r : ℝ, 0 ≤ r ∧
            levi (H n) Φ x = (r : ℂ) • radialForm (diff (H n) Φ x)) := by
  let := h.charted
  intro Y hs hp
  obtain ⟨O,hO,w,hw⟩ := hk
  obtain ⟨V,C,ho,hi,hc,hs',hr⟩ := rank_above h hd hne hn hO w hw hY hU hy hs hp
  have hsub := hs'.trans inter_subset_left
  refine ⟨V,C,ho,hi,hc,hsub,?_⟩
  intro μ β hb hg hμ hmem x hx hC
  have hm : 0 < μ := by exact_mod_cast (show (0:ℝ) < (μ:ℝ) by linarith)
  obtain ⟨⟨m₀⟩,hex⟩ := lemma_4_1_thick h hd hne hY hm hO w.metric hmem
  obtain ⟨m,he⟩ := hex m₀
  have hxU : x ∈ U \ Y := ⟨hsub (subset_closure hx.1),hx.2⟩
  have hu := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have hf := hu.at_point (hU.sdiff hY.isClosed) hxU
  have ha := hr m₀ m μ β he.2.1 hb hg hμ x hx hC
  exact ⟨(constraint_iff_flat hf (hu.semipos x hxU)).mpr ha,
    (regularFlat_iff hf (hu.semipos x hxU)).mp ha.2⟩

/-- Exclusion on all (j+1)D with j ≥ 2⌈β+1⌉ and on all Y_k mapping to that order. -/
theorem obstruction_thick (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    0 ≤ β → WeilPower A D Φ β →
    (∀ C : ℝ, ∃ᶠ x in punctured Y, C < Φ x ∧
      (ddcu n Φ x ^ 2 ≠ 0 ∨ radial11 n Φ x * ddcu n Φ x ≠ 0)) →
    let d := 2 * endpointExponent β
    (∀ j ≥ d, Line.classThick A D j ∉ Line.unitaryThickClasses h hd j) ∧
    ∀ k, mMax D hY * (d+1) ≤ k+1 →
      Line.classOn A D k ∉ Line.unitaryClasses h (supportAnalytic A D) k := by
  let := h.charted
  intro Y hs hp hb hg he d
  have hn : 2 ≤ n := by
    by_contra! hlt
    obtain ⟨x,⟨_,hx⟩,hxU⟩ := ((he 0).and_eventually (eventually_punctured hU hu)).exists
    have hf : SmoothAt (H n) Φ x :=
      Coordinates.smooth_pull (hs.contMDiffAt ((hU.sdiff hY.isClosed).mem_nhds hxU))
    have hlow := constraint_low hf (by omega)
    exact hx.elim (fun h => h hlow.1) (fun h => h hlow.2)
  obtain ⟨V,C,ho,hi,_,_,hr⟩ := radial_above_of_thick h hd hne hn hk hY hU hu hs hp
  have hf : Line.classThick A D d ∉ Line.unitaryThickClasses h hd d := by
    intro hmem
    obtain ⟨z,⟨hz,hz'⟩,hzV⟩ := ((he C).and_eventually (eventually_punctured ho hi)).exists
    have he' := (hr _ β hb hg (endpoint_ge β) hmem z hzV hz).1
    exact hz'.elim (fun h => h he'.1) (fun h => h he'.2)
  exact ⟨fun _ hj h' => hf (Line.thick_mono h hd hj h'),
    fun _ hk h' => hf (Line.to_thick h hd hY hk h')⟩

end DivisorNeighborhoods.VersionSeven
