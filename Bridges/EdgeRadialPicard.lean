module

public import Bridges.EdgeRadialHigh

/-!
# A second obstruction via the radial wedge

The two tests can alternate on arbitrarily high points approaching Y.
Neither a uniform lower rank nor divergence along all of Y is needed.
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
theorem obstruction_radial (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    0 < β → WeilPower A D Φ β →
    (∀ C : ℝ, ∃ᶠ x in punctured Y, C < Φ x ∧
      (ddcu n Φ x ^ 2 ≠ 0 ∨ radial11 n Φ x * ddcu n Φ x ≠ 0)) →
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
  have hn : 2 ≤ n := by
    by_contra! hlt
    obtain ⟨x,⟨_,hx⟩,hxU⟩ := ((he 0).and_eventually (eventually_punctured hU hu)).exists
    have hf : SmoothAt (H n) Φ x :=
      Coordinates.smooth_pull (hs.contMDiffAt ((hU.sdiff hY.isClosed).mem_nhds hxU))
    have hlow := constraint_low hf (by omega)
    exact hx.elim (fun h => h hlow.1) (fun h => h hlow.2)
  obtain ⟨V,C,ho,hi,_,_,hr⟩ := radial_above_of_class h hd hne hn hk hY hU hu hs hp
  have hf : ¬ FlatNear h (supportAnalytic A D) K (onDivisor h hd K) := by
    intro hf'
    have hmem := (Line.classOn_mem_iff h hd K).mpr hf'
    obtain ⟨z,⟨hz,hz'⟩,hzV⟩ := ((he C).and_eventually (eventually_punctured ho hi)).exists
    have he' := (hr _ β hb.le hg (endpoint_ge β) hmem z hzV hz).1
    exact hz'.elim (fun h => h he'.1) (fun h => h he'.2)
  refine ⟨order_positive_endpoint (WeilOrder.positive hd hY hne) hb,?_,?_⟩
  · exact fun k hle hmem => hf (Line.flatNear_mono h hd hle ((Line.classOn_mem_iff h hd k).mp hmem))
  intro I V ho hc b P τ₀ hτ
  exact first_missing_section h hd hf ho hc b τ₀ hτ

end DivisorNeighborhoods.VersionSeven
