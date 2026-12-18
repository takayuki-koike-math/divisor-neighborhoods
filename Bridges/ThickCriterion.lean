module

public import Bridges.ThickSections

/-!
# The v7 growth theorem via the actual nonreduced divisor (2μ+1)D

The order along the reduced support and the order along the divisor
are computed for the same prescribed section at level zero.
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

open Lecture.Line (classOn unitaryClasses)

/-- v7's explicit radius and rank conditions. The choice of the
reference metric precedes the bound and is completely arbitrary. -/
theorem theorem_1_3_1_thick (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β →
    ∀ (O : TopologicalSpace.Opens X), Y ⊆ O → ∀ m₀ : (lineOver A D O).data.Metric,
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in punctured (Shrink.inside O Y),
        Φ x.val ≤ C * radiusOver O hd m₀ x ^ (-β)) →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let d := 2 * endpointExponent β
    let K := mMax D hY * (d+1) - 1
    (∀ j ≥ d, Line.classThick A D j ∉ Line.unitaryThickClasses h hd j) ∧
    (∀ k ≥ K, classOn A D k ∉ unitaryClasses h (supportAnalytic A D) k) ∧
    (∃! e, Line.FailurePair
      (fun k => classOn A D k ∈ unitaryClasses h (supportAnalytic A D) k)
      (fun j => Line.classThick A D j ∈ Line.unitaryThickClasses h hd j) (mMax D hY) d e) ∧
    ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V),
      ∀ τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0), Line.Generates τ₀ →
        ∃! e : ℕ × ℕ, 1 ≤ e.1 ∧
          Line.FailurePair (Line.onReducedPower h hd ho hc b τ₀)
            (Line.onDivisorPower h hd ho hc b τ₀) (mMax D hY) d e := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb O hO m₀ hg hr d K
  let F := WeilFrames.choose A hd
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) ho Subset.rfl
    exact hz' hz
  have he : ∀ t : ℝ, ∃ᶠ x in punctured Y, t < Φ x ∧
      (ddcu n Φ x ^ 2 ≠ 0 ∨ radial11 n Φ x * ddcu n Φ x ≠ 0) := fun t =>
    ((ht.eventually (eventually_gt_atTop t)).and (eventually_punctured hU hu)).frequently.mono
      fun x hx => ⟨hx.1,Or.inl ((ddcu_nonzero_iff Φ x 2).mpr (hr x hx.2))⟩
  obtain ⟨hd',hK⟩ := obstruction_thick h hd hne hk hY hU hu hs hp hb.le
    ((power_over h O hd m₀ hY hO).mpr hg) he
  have hf := hd' d le_rfl
  refine ⟨hd',?_,Line.paired_classes h hd hY hf,?_⟩
  · intro k hk'
    apply hK
    change mMax D hY * (d+1) ≤ k+1
    unfold K at hk'
    omega
  intro I V ho hc b τ₀ hτ
  exact Line.paired_sections h hd ho hc b hY hf τ₀ hτ

end DivisorNeighborhoods.VersionSeven
