module

public import Bridges.ThickAdapted
public import Bridges.ThickMetric
public import Bridges.PrimitiveV7Chern
public import Bridges.ThickRestrict

/-!
# Gluing from exactly the thickening in the proof of Lemma 4.1

For q = 2μ + 1 a single generator on qD suffices. No compatibility
with a generator on Y or comparison on a larger thickening enters here.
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


/-- The metric obtained using the nonreduced comparison sheaf. -/
theorem estimates_of_thick (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ}
    {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    (a : Fundamental.Metric (Atlas.open_pure h O))
    (he : Line.classThick A D (2*μ) ∈ Line.unitaryThickClasses h hd (2*μ)) :
    letI := h.charted
    letI := h.complex ∞
    let F := WeilFrames.choose A hd
    let L := F.frames.bundle h
    let G := F.frames.equations h
    ∀ H₀ : Reference L, ∃ Hμ : Reference L, estimates a (Shrink.inside O (supportOf A D))
      (Hμ.weight F.cover G ∘ Subtype.val) (H₀.radius F.cover G ∘ Subtype.val) μ ∧
        Primitive.WithOrder (supportOf A D) (O : Set X) F.frames.W G.w (2*μ+1)
          (Hμ.curvatureForm F.cover) ∧
        (∃ K : Set X, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, ∀ i, Hμ.r i x = H₀.r i x) := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro F L G H₀
  obtain ⟨I,V,ho,hc,b,s,hs⟩ := (Line.classThick_mem_iff h hd (2*μ)).mp he
  let p := Line.divisorCommon h hd ho hc b
  let R := EqualNormRefinement.comparison L p Prod.snd (fun _ _ hi => hi.2)
  let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
  obtain ⟨B,hB₀,hB⟩ := F.jet_data h hY hne
  obtain ⟨a'⟩ := Line.adapted_thick h (j := 2*μ) hd hY p.covers C B hB₀ s hs
  obtain ⟨Hμ,hbnd,hp,hK⟩ := Shrink.metric_of_adapted F.cover hO (openBackground h a) G H₀ hY hB
    R a'
  refine ⟨Hμ,(open_estimates h a ?_).mpr hbnd,hp,hK⟩
  intro x hx
  rw [← Shrink.weight O F.cover G Hμ]
  exact (Shrink.reference O Hμ).weight_smooth (Shrink.covers O F.cover)
    (Shrink.equations O G) hx

/-- Simultaneous estimates and a smooth primitive for exactly the same ANNS metric. -/
theorem lemma_4_1_primitive (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ} (hμ : 0 < μ)
    {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    (a : Fundamental.Metric (Atlas.open_pure h O))
    (he : Line.classThick A D (2*μ) ∈ Line.unitaryThickClasses h hd (2*μ)) :
    let P := (WeilFrames.line A D).data
    Nonempty P.Metric ∧ ∀ m₀ : P.Metric, ∃ m : P.Metric,
      MetricConclusion h hd a m₀ m μ ∧ WeilFrames.HasPrimitive h hd m (O : Set X) (2*μ+1) ∧
      WeilFrames.LocalChange (O : Set X) m₀ m := by
  let := h.charted
  let := h.complex ∞
  intro P
  refine ⟨P.metric_exists_countable,?_⟩
  intro m₀
  let F := WeilFrames.choose A hd
  let R₀ := (F.lineCharts h).reference m₀
  obtain ⟨R,hr,hp,hK⟩ := estimates_of_thick h hd hne hY hO a he R₀
  refine ⟨(F.lineCharts h).metric R,metricConclusion_of_estimates h hd hY hμ hO a m₀ _ ?_,?_,
    F.localChange_metric h m₀ R hK⟩
  · rw [show WeilFrames.logNorm hd ((F.lineCharts h).metric R) = _ from F.log_metric h R,
      show WeilFrames.sectionRadius hd m₀ = _ from F.section_radius_reference h m₀]
    exact hr
  · unfold WeilFrames.HasPrimitive
    rw [F.chernSection_metric h R]
    exact hp

/-- Lemma 4.1 for actual ANNS metrics and a single comparison on (2μ+1)D. -/
theorem lemma_4_1_thick (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ} (hμ : 0 < μ)
    {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    (a : Fundamental.Metric (Atlas.open_pure h O))
    (he : Line.classThick A D (2*μ) ∈ Line.unitaryThickClasses h hd (2*μ)) :
    let P := (WeilFrames.line A D).data
    Nonempty P.Metric ∧ ∀ m₀ : P.Metric, ∃ m : P.Metric, MetricConclusion h hd a m₀ m μ := by
  intro P
  obtain ⟨hn,hm⟩ := lemma_4_1_primitive h hd hne hY hμ hO a he
  refine ⟨hn,?_⟩
  intro m₀
  obtain ⟨m,hb,_⟩ := hm m₀
  exact ⟨m,hb⟩

end DivisorNeighborhoods.VersionSeven
