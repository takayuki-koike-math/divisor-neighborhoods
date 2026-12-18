module

public import Bridges.ProofV7Independent

/-!
# Theorem 1.3 (1) with independently local data

The quantifiers follow v7. The function is defined on U minus Y only.
Its radius is the norm of the canonical section for a metric defined
on an arbitrary open R containing Y. A Kähler neighborhood exists,
with no specified relationship to U or R.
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


/-- A finite upper bound, and the unique first failure for every fixed
comparison and every chosen generator. A different lift may be chosen
at each lower order. -/
theorem theorem_1_3_1_on_complement (hne : D ≠ 0) (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hi : supportOf A D ⊆ U) :
    let Y := supportOf A D
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY.isClosed⟩
    let g := Atlas.open_pure h P
    letI := g.charted
    let near := comap (Subtype.val : P → X) (𝓝ˢ Y)
    ∀ f : P → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f → Plurisubharmonic g f univ →
      Tendsto f near atTop → (∀ x, 2 ≤ (complexHessian n f x).rank) → 0 < β →
      ∀ R : TopologicalSpace.Opens X, Y ⊆ R → ∀ r : (lineOver A D R).data.Metric,
        (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in near, ∀ hx : x.val ∈ R,
          f x ≤ B * radiusOver R hd r ⟨x.val,hx⟩ ^ (-β)) →
        let d := 2 * endpointExponent β
        FailureOrders h hd hY d ∧
        ∀ {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : Y ⊆ ⋃ i, W i)
          (b : Ueda.Flat.Cocycle W),
          let M := Line.comparisonModule h hd ho hc b
          ∀ τ₀ : Line.H0 (M 0), Line.Generates τ₀ →
            ∃! m : ℕ, 1 ≤ m ∧ m ≤ mMax D hY * (d+1) - 1 ∧
              (¬ ∃ τ : Line.H0 (M m), Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = τ₀) ∧
              ∀ j, (∃ τ : Line.H0 (M j), Line.Generates τ ∧
                restrictComparison h hd ho hc b j τ = τ₀) ↔ j < m := by
  intro Y P g
  let := g.charted
  intro near f hs hp ht hr hb R hR r hg d
  obtain ⟨O,hO,w,hw⟩ := hk
  obtain ⟨m₀⟩ := (lineOver A D O).data.metric_exists_countable
  obtain ⟨u,_,hs',hp',ht',hg',hr'⟩ := local_test h hd hO hY hU hi f hs hp ht hr R hR r hg m₀
  have he := theorem_1_3_1_neighborhood h hd (L := Shrink.inside O U) hne hO w hw hY
    (hU.preimage continuous_subtypeVal) (fun _ hx => hi hx)
    hs' hp' ht' hb m₀ hg' hr'
  refine ⟨he,?_⟩
  intro I W ho hc b M τ₀ hτ
  exact FailureOrders.first_failure h hd he ho hc b τ₀ hτ

end DivisorNeighborhoods.VersionSeven
