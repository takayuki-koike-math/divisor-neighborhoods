module

public import Bridges.EdgeConstraint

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

include hd in
/-- Directly from the single Picard group condition, with a common
neighborhood and threshold chosen before the order or exponent. -/
theorem radial_above_of_class (hne : D ≠ 0) (hn : 2 ≤ n)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) → Plurisubharmonic h Φ (U \ Y) →
    ∃ (V : Set X) (C : ℝ), IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∀ (μ : ℕ) (β : ℝ), 0 ≤ β → WeilPower A D Φ β → β + 1 ≤ (μ : ℝ) →
        let k := Ideals.orderFor (mMax D hY) μ
        Line.classOn A D k ∈ Line.unitaryClasses h (supportAnalytic A D) k →
        ∀ x ∈ V \ Y, C < Φ x → LeviConstraint n Φ x ∧
          (diff (H n) Φ x ≠ 0 → ∃! r : ℝ, 0 ≤ r ∧
            levi (H n) Φ x = (r : ℂ) • radialForm (diff (H n) Φ x)) := by
  let := h.charted
  intro Y hs hp
  obtain ⟨V,C,ho,hi,hc,hsub,hr⟩ := rank_above_of_class h hd hne hn hk hY hU hy hs hp
  refine ⟨V,C,ho,hi,hc,hsub,?_⟩
  intro μ β hb hg hμ k hmem x hx hC
  have hxU : x ∈ U \ Y := ⟨hsub (subset_closure hx.1),hx.2⟩
  have hu := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have hf := hu.at_point (hU.sdiff hY.isClosed) hxU
  have ha := hr μ β hb hg hμ hmem x hx hC
  exact ⟨(constraint_iff_flat hf (hu.semipos x hxU)).mpr ha,
    (regularFlat_iff hf (hu.semipos x hxU)).mp ha.2⟩

end DivisorNeighborhoods.VersionSeven
