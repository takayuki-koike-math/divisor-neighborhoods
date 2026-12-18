module

public import Bridges.EdgeOrder
public import Bridges.TwistTheorem

/-!
# Theorem 1.3(1) with the endpoint order

This supplements the strict choice of μ in version 7. The rank
condition can also be tested by the exterior square arbitrarily close
to the support. All comparisons use the original infinitesimal spaces.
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
theorem endpoint_of_square (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, ddcu n Φ x ^ 2 ≠ 0) →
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
  intro Y hs hp ht hb hg he K
  have hf := obstruction_of_power h hd hne hk hY hU hu hs hp ht hb hg he _ (endpoint_ge β)
  refine ⟨order_positive_endpoint (WeilOrder.positive hd hY hne) hb,?_,?_⟩
  · exact fun k hle hmem => hf k hle ((Line.classOn_mem_iff h hd k).mp hmem)
  intro I V ho hc b P τ₀ hτ
  exact first_missing_section h hd (hf K le_rfl) ho hc b τ₀ hτ

/-- v7's explicit radius and rank conditions. The choice of the
reference metric precedes the bound and is completely arbitrary. -/
theorem theorem_1_3_1_endpoint (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β →
    let F := WeilFrames.choose A hd
    ∀ H₀ : Reference (F.frames.bundle h),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in punctured Y,
        Φ x ≤ C * H₀.radius F.cover (F.frames.equations h) x ^ (-β)) →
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
  intro Y hs hp ht hb F H₀ hg hr
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) ho Subset.rfl
    exact hz' hz
  apply endpoint_of_square h hd hne hk hY hU hu hs hp ht hb ((F.power_iff h hY H₀).mpr hg)
  exact (eventually_punctured hU hu).frequently.mono
    fun x hx => (ddcu_nonzero_iff Φ x 2).mpr (hr x hx)

end DivisorNeighborhoods.VersionSeven
