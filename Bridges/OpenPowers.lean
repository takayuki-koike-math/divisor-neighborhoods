module

public import Bridges.OpenTheorem
public import Bridges.LecturePower

/-!
# Nonvanishing powers of ddᶜΦ and finite type

The square alone detects the rank hypothesis. Its vanishing in every
admitted chart also follows from one flat comparison at the explicit
order. No background form is used in the statement of the test.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


/-- The metric may exist on a smaller neighborhood. The points at which
the square is nonzero need only accumulate at the support. -/
theorem obstruction_of_power (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, ddcu n Φ x ^ 2 ≠ 0) →
    ∀ μ : ℕ, β + 1 ≤ (μ : ℝ) →
      ∀ k ≥ Ideals.orderFor (mMax D hY) μ,
        ¬ FlatNear h (supportAnalytic A D) k (onDivisor h hd k) := by
  let := h.charted
  intro Y hs hp ht hb hg he
  apply local_obstruction h hd hne hk hY hU hu hs hp ht hb hg
  exact he.mono fun x hx => (ddcu_nonzero_iff Φ x 2).mp hx

/-- Fixed-generator version with no matrix ranks or metric powers in the
nonvanishing hypothesis. -/
theorem theorem_1_3_1_square (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, ddcu n Φ x ^ 2 ≠ 0) →
    let K := Ideals.orderFor (mMax D hY) (exponent β)
    ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V),
      let P := Line.comparisonModule h hd ho hc b
      ∀ τ₀ : Line.H0 (P 0), Line.Generates τ₀ →
        ∃! l : ℕ, 1 ≤ l ∧ l ≤ K ∧ ∀ k,
          (∃ τ : Line.H0 (P k), Line.Generates τ ∧ restrictComparison h hd ho hc b k τ = τ₀) ↔
            k < l := by
  let := h.charted
  intro Y hs hp ht hb hg he K I V ho hc b P τ₀ hτ
  have hf := obstruction_of_power h hd hne hk hY hU hu hs hp ht hb hg he _ (exponent_gt β).le
    K le_rfl
  exact first_missing_section h hd hf ho hc b τ₀ hτ

/-- Under a flat comparison, every power from the square onwards vanishes
as a form near Y, in every admitted chart. This includes dimensions 0 and 1. -/
theorem powers_vanish (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    ∀ μ : ℕ, β + 1 ≤ (μ : ℝ) →
    let k := Ideals.orderFor (mMax D hY) μ
    FlatNear h (supportAnalytic A D) k (onDivisor h hd k) →
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∀ x ∈ V \ Y, ∀ j : ℕ, 2 ≤ j →
        ddcu n Φ x ^ j = 0 ∧
          ∀ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ → x ∈ c.source →
            complexLevi (Φ ∘ c.symm) (c x) ^ j = 0 := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  intro Y hs hp ht hb hg μ hμ k he
  have hex : ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1 := by
    by_cases hn : 2 ≤ n
    · obtain ⟨V,ho,hi,hK,hsub,hr,_⟩ :=
        shrink_at_order h hd hn hne hk hY hU hu hs hp ht hb hg μ hμ he
      exact ⟨V,ho,hi,hK,hsub,hr⟩
    obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between hY hU hu
    have hi : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
    refine ⟨interior K,isOpen_interior,h₁,hK.of_isClosed_subset isClosed_closure hi,
      hi.trans h₂,fun x _ => ?_⟩
    have hr := Matrix.rank_le_card_height (complexHessian n Φ x)
    rw [Fintype.card_fin] at hr
    omega
  obtain ⟨V,ho,hi,hK,hsub,hr⟩ := hex
  refine ⟨V,ho,hi,hK,hsub,?_⟩
  intro x hx j hj
  have hlt : (complexHessian n Φ x).rank < j := lt_of_le_of_lt (hr x hx) hj
  refine ⟨(ddcu_power_iff Φ x j).mpr hlt,?_⟩
  intro c hc hx'
  have hu' : SmoothAt (H n) Φ x :=
    Coordinates.smooth_pull (hs.contMDiffAt ((hU.sdiff hY.isClosed).mem_nhds
      ⟨hsub (subset_closure hx.1),hx.2⟩))
  have hu'' : SmoothAt (H n) Φ (c.symm (c x)) := by rwa [c.left_inv hx']
  have ht' := (hessian_tests h hc (c.map_source hx') hu'').2
  rw [c.left_inv hx', ← hessian_rank hu'] at ht'
  rwa [levi_power_iff,ht']

end DivisorNeighborhoods.VersionSeven
