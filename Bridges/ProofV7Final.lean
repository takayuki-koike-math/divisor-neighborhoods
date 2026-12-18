module

public import Bridges.ProofV7Orders

/-!
# Theorem 1.3 (1) in a local Kähler charted neighborhood

No ambient function, metric, or global Kähler form is used as analytic
input. The obstruction concerns the actual ANNS line of the divisor on X.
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


variable {L : Set O} {f : O → ℝ}

/-- A divergent function only needs to have rank at least two
arbitrarily close to the support. -/
theorem theorem_1_3_1_local (hne : D ≠ 0)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hL : IsOpen L) (hi : Shrink.inside O (supportOf A D) ⊆ L) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f (L \ Y) → Plurisubharmonic g f (L \ Y) →
    Tendsto f (punctured Y) atTop → 0 < β →
    ∀ m₀ : (lineOver A D O).data.Metric,
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, f x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
      (∃ᶠ x in punctured Y, 2 ≤ (complexHessian n f x).rank) →
      FailureOrders h hd hY (2 * endpointExponent β) := by
  intro g
  let := g.charted
  intro Y hs hp ht hb m₀ hg hr
  apply obstruction_local h hd hne hO w hw hY hL hi hs hp hb.le m₀ hg
  intro C
  exact (hr.and_eventually (ht.eventually (eventually_gt_atTop C))).mono fun x hx =>
    ⟨hx.2,Or.inl ((ddcu_nonzero_iff f x 2).mpr hx.1)⟩

/-- In particular the rank hypothesis as stated in v7 suffices. -/
theorem theorem_1_3_1_neighborhood (hne : D ≠ 0)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hL : IsOpen L) (hi : Shrink.inside O (supportOf A D) ⊆ L) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f (L \ Y) → Plurisubharmonic g f (L \ Y) →
    Tendsto f (punctured Y) atTop → 0 < β →
    ∀ m₀ : (lineOver A D O).data.Metric,
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, f x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
      (∀ x ∈ L \ Y, 2 ≤ (complexHessian n f x).rank) →
      FailureOrders h hd hY (2 * endpointExponent β) := by
  intro g
  let := g.charted
  let := g.complex ∞
  intro Y hs hp ht hb m₀ hg hr
  let F := WeilFrames.choose A hd
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.localEquations h O).puncture_nonempty (F.localCover h O)
      (Shrink.nonempty hO (support_nonempty A hne)) ho Subset.rfl
    exact hz' hz
  exact theorem_1_3_1_local h hd hne hO w hw hY hL hi hs hp ht hb m₀ hg
    ((eventually_punctured hL hi).frequently.mono hr)

end DivisorNeighborhoods.VersionSeven
