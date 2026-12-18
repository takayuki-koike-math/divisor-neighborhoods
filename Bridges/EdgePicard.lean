module

public import Bridges.EdgeTheorem
public import Bridges.EdgeAbove

/-!
# Theorem 1.3(1) with the ANNS Cartier bundle

The high superlevel criterion only requires arbitrarily high points of
rank at least two in each punctured neighborhood. The last statement
has the growth and rank assumptions of v7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport classOn unitaryClasses cartierOn)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


/-- The improved bound works simultaneously for the intrinsic
Cartier class and for all fixed initial sections. -/
theorem obstruction_above (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    0 < β → WeilPower A D Φ β →
    (∀ C : ℝ, ∃ᶠ x in punctured Y, C < Φ x ∧ ddcu n Φ x ^ 2 ≠ 0) →
    let K := Ideals.orderFor (mMax D hY) (endpointExponent β)
    1 ≤ K ∧
    (∀ k ≥ K, classOn A D k ∉ unitaryClasses h (supportAnalytic A D) k) ∧
    ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V),
      let P := Line.comparisonModule h hd ho hc b
      ∀ τ₀ : Line.H0 (P 0), Line.Generates τ₀ →
        ∃! l : ℕ, 1 ≤ l ∧ l ≤ K ∧ ∀ k,
          (∃ τ : Line.H0 (P k), Line.Generates τ ∧ restrictComparison h hd ho hc b k τ = τ₀) ↔
            k < l := by
  let := h.charted
  intro Y hs hp hb hg he K
  obtain ⟨x,_,hx⟩ := (he 0).exists
  have hn : 2 ≤ n := ((ddcu_nonzero_iff Φ x 2).mp hx).trans
    ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin n))
  obtain ⟨V,C,ho,hi,_,_,hr⟩ := rank_above_of_class h hd hne hn hk hY hU hu hs hp
  have hf : ¬ FlatNear h (supportAnalytic A D) K (onDivisor h hd K) := by
    intro hf'
    have hmem := (Line.classOn_mem_iff h hd K).mpr hf'
    obtain ⟨z,⟨hz,hz'⟩,hzV⟩ := ((he C).and_eventually (eventually_punctured ho hi)).exists
    exact (hr _ β hb.le hg (endpoint_ge β) hmem z hzV hz).1.not_gt
      ((ddcu_nonzero_iff Φ z 2).mp hz')
  refine ⟨order_positive_endpoint (WeilOrder.positive hd hY hne) hb,?_,?_⟩
  · exact fun k hle hmem => hf (Line.flatNear_mono h hd hle ((Line.classOn_mem_iff h hd k).mp hmem))
  intro I V ho hc b P τ₀ hτ
  exact first_missing_section h hd hf ho hc b τ₀ hτ

/-- v7's explicit radius and rank conditions. The choice of the
reference metric precedes the bound and is completely arbitrary. -/
theorem theorem_1_3_1_chern (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β →
    ∀ m₀ : (WeilFrames.line A D).data.Metric,
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in punctured Y,
        Φ x ≤ C * WeilFrames.sectionRadius hd m₀ x ^ (-β)) →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let K := Ideals.orderFor (mMax D hY) (endpointExponent β)
    1 ≤ K ∧
    (∀ k ≥ K, classOn A D k ∉ unitaryClasses h (supportAnalytic A D) k) ∧
    ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V),
      let P := Line.comparisonModule h hd ho hc b
      ∀ τ₀ : Line.H0 (P 0), Line.Generates τ₀ →
        ∃! l : ℕ, 1 ≤ l ∧ l ≤ K ∧ ∀ k,
          (∃ τ : Line.H0 (P k), Line.Generates τ ∧ restrictComparison h hd ho hc b k τ = τ₀) ↔
            k < l := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb m₀ hg hr
  let F := WeilFrames.choose A hd
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) ho Subset.rfl
    exact hz' hz
  apply obstruction_above h hd hne hk hY hU hu hs hp hb ((canonical_power h hd hY m₀).mpr hg)
  intro C
  exact ((ht.eventually (eventually_gt_atTop C)).and (eventually_punctured hU hu)).frequently.mono
    fun x hx => ⟨hx.1,(ddcu_nonzero_iff Φ x 2).mpr (hr x hx.2)⟩

end DivisorNeighborhoods.VersionSeven
