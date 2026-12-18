module

public import Bridges.ProofV7Rigidity

/-!
# Simultaneous exclusion of both systems of infinitesimal neighborhoods

The frequent obstruction can occur on a very sparse sequence of levels.
The line bundle and its restrictions are those on X. The entire analytic
argument takes place on O.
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

/-- Both systems of first failures, with varying flat comparison, and
also for every fixed comparison and generating section on the reduction. -/
def FailureOrders (hY : IsCompact (supportOf A D)) (d : ℕ) : Prop :=
  let Y := supportOf A D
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
          (Line.onDivisorPower h hd ho hc b τ₀) (mMax D hY) d e

theorem failureOrders_iff (hY : IsCompact (supportOf A D)) (d : ℕ) :
    FailureOrders h hd hY d ↔ Line.classThick A D d ∉ Line.unitaryThickClasses h hd d := by
  refine ⟨fun ho => ho.1 d le_rfl,?_⟩
  intro hf
  refine ⟨fun _ hj h' => hf (Line.thick_mono h hd hj h'),?_,Line.paired_classes h hd hY hf,?_⟩
  · exact fun k hk h' => hf (Line.to_thick h hd hY (show mMax D hY * (d+1) ≤ k+1 by omega) h')
  intro I V ho hc b τ₀ hτ
  exact Line.paired_sections h hd ho hc b hY hf τ₀ hτ

variable {L : Set O} {f : O → ℝ}

theorem obstruction_local (hne : D ≠ 0)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hL : IsOpen L) (hi : Shrink.inside O (supportOf A D) ⊆ L) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f (L \ Y) → Plurisubharmonic g f (L \ Y) → 0 ≤ β →
    ∀ m₀ : (lineOver A D O).data.Metric,
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, f x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
      (∀ C : ℝ, ∃ᶠ x in punctured Y, C < f x ∧
        (ddcu n f x ^ 2 ≠ 0 ∨ radial11 n f x * ddcu n f x ≠ 0)) →
      FailureOrders h hd hY (2 * endpointExponent β) := by
  intro g
  let := g.charted
  intro Y hs hp hb m₀ hg he
  have hn : 2 ≤ n := by
    by_contra! hlt
    obtain ⟨x,⟨_,hx⟩,hxL⟩ := ((he 0).and_eventually (eventually_punctured hL hi)).exists
    have hf : SmoothAt (H n) f x :=
      Coordinates.smooth_pull (hs.contMDiffAt ((hL.sdiff (Shrink.compact hO hY).isClosed).mem_nhds hxL))
    have hlow := constraint_low hf (by omega)
    exact hx.elim (fun h => h hlow.1) (fun h => h hlow.2)
  obtain ⟨V,ho,hy,_,_,hall⟩ := rigidity_local h hd hne hn hO w hw hY hL hi
  obtain ⟨C,_,hr⟩ := hall f hs hp
  apply (failureOrders_iff h hd hY _).mpr
  intro hmem
  obtain ⟨z,⟨hz,hz'⟩,hzV⟩ := ((he C).and_eventually (eventually_punctured ho hy)).exists
  have he' := (hr m₀ _ β hb hg (endpoint_ge β) hmem z hzV hz).1
  exact hz'.elim (fun h => h he'.1) (fun h => h he'.2)

end DivisorNeighborhoods.VersionSeven
