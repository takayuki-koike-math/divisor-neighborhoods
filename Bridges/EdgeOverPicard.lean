module

public import Bridges.EdgeRestrictChern

/-!
# Local-metric statements for Lemma 4.1 and Theorem 1.3(1)

Use an arbitrary reference metric on an open neighborhood of Y.
The Picard condition and the order of the jet are measured on X.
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

/-- Even the reference metric can be local. The background in (4.5) need
only be Hermitian. Closedness enters later, through the Stokes identities. -/
theorem lemma_4_1_over (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ} (hμ : 0 < μ)
    (hO : supportOf A D ⊆ O) (a : Fundamental.Metric (Atlas.open_pure h O))
    (he : let k := Ideals.orderFor (mMax D hY) μ
          Line.classOn A D k ∈ Line.unitaryClasses h (supportAnalytic A D) k) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let P := (lineOver A D O).data
    Nonempty P.Metric ∧ ∀ m₀ : P.Metric, ∃ m : P.Metric,
      estimates a (Shrink.inside O (supportOf A D)) (weightOver O hd m) (radiusOver O hd m₀) μ ∧
      smallOver h hd a m₀ m μ ∧
      (∀ x : O, x.val ∈ supportOf A D → chernAt g m x = 0) ∧
      (∀ x : O, x.val ∉ supportOf A D → chernAt g m x = ddcu n (weightOver O hd m) x) ∧
      (∀ T : TopologicalSpace.Opens O, m.realClass T = m₀.realClass T) ∧
      (∀ T : TopologicalSpace.Opens O, P.realD T 1
        (m₀.realPrimitive m T) = m.chernReal T - m₀.chernReal T) := by
  intro g
  let := g.charted
  intro P
  refine ⟨P.metric_exists_countable,?_⟩
  intro m₀
  let F := WeilFrames.choose A hd
  obtain ⟨⟨r₀⟩,hex⟩ := lemma_4_1_chern h hd hne hY hμ hO a he
  obtain ⟨r,hr⟩ := hex r₀
  let m := F.restrictMetric h O r
  have hs : smallOver h hd a m₀ m μ :=
    change_reference h O hd a (F.restrictMetric h O r₀) m₀ m hY hO
      ((F.small_restrict h O a r₀ r).mpr hr.2.1)
  refine ⟨m,(smallOver_iff h O hd m a m₀ hY hO).mp hs,hs,?_,
    fun _ hx => chern_over h O hd m hx,m₀.mini_2_21 m,m₀.exact_difference m⟩
  exact fun x hx => (F.restrict_chern h O r x).trans (hr.2.2.1 _ hx)

open Lecture.Line (classOn unitaryClasses)

/-- v7's explicit radius and rank conditions. The choice of the
reference metric precedes the bound and is completely arbitrary. -/
theorem theorem_1_3_1_over (hne : D ≠ 0)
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
  intro Y hs hp ht hb O hO m₀ hg hr
  let F := WeilFrames.choose A hd
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) ho Subset.rfl
    exact hz' hz
  apply obstruction_above h hd hne hk hY hU hu hs hp hb ((power_over h O hd m₀ hY hO).mpr hg)
  intro C
  exact ((ht.eventually (eventually_gt_atTop C)).and (eventually_punctured hU hu)).frequently.mono
    fun x hx => ⟨hx.1,(ddcu_nonzero_iff Φ x 2).mpr (hr x hx.2)⟩

end DivisorNeighborhoods.VersionSeven
