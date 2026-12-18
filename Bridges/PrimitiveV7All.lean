module

public import Bridges.ThickGluing
public import Bridges.PrimitiveV7Derivative

/-!
# The finite-order construction, including the restriction in (4.6)

Every positive divisor order yields a smooth primitive. For the three
inequalities use the order q = 2μ + 1 of version 7.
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

/-- Construction of the primitive at any order, including q = 1.
This statement uses no background metric on the base. -/
theorem primitive_on_thick (hne : D ≠ 0) (hY : IsCompact (supportOf A D))
    {j : ℕ} {O : Set X} (ho : IsOpen O) (hO : supportOf A D ⊆ O)
    (he : Line.classThick A D j ∈ Line.unitaryThickClasses h hd j) :
    let P := (WeilFrames.line A D).data
    Nonempty P.Metric ∧ ∀ m₀ : P.Metric, ∃ m : P.Metric,
      WeilFrames.HasPrimitive h hd m O (j+1) ∧ WeilFrames.LocalChange O m₀ m := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro P
  refine ⟨P.metric_exists_countable,?_⟩
  intro m₀
  let F := WeilFrames.choose A hd
  let L := F.frames.bundle h
  let G := F.frames.equations h
  let H₀ := (F.lineCharts h).reference m₀
  obtain ⟨I,V,ho',hc,b,s,hs⟩ := (Line.classThick_mem_iff h hd j).mp he
  let p := Line.divisorCommon h hd ho' hc b
  let B := EqualNormRefinement.comparison L p Prod.snd (fun _ _ hi => hi.2)
  let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
  obtain ⟨J,hJ,hA⟩ := F.jet_data h hY hne
  obtain ⟨a⟩ := Line.adapted_thick h hd hY p.covers C J hJ s hs
  obtain ⟨ρ,hρ⟩ := Gluing.Partition.exists_inside a hY ho hO
  let R := B.corrected F.cover G H₀ hA a ρ
  refine ⟨(F.lineCharts h).metric R,?_,F.localChange_metric h m₀ R
    (B.corrected_outside F.cover G H₀ hA a ρ hρ)⟩
  unfold WeilFrames.HasPrimitive
  rw [F.chernSection_metric h R]
  exact B.corrected_primitive F.cover G H₀ hA a ρ (by omega) hY ho hO

/-- Start on Y_k and perform the restriction of the generating section to qD
in the proof of Lemma 4.1. The cutoff only changes the metric on a compact
subset of the specified open neighborhood. -/
theorem lemma_4_1_from_power (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ k : ℕ} (hμ : 0 < μ)
    {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    (a : Fundamental.Metric (Atlas.open_pure h O))
    (hk : mMax D hY * (2*μ+1) ≤ k+1)
    (he : Line.classOn A D k ∈ Line.unitaryClasses h (supportAnalytic A D) k) :
    let P := (WeilFrames.line A D).data
    Nonempty P.Metric ∧ ∀ m₀ : P.Metric, ∃ m : P.Metric,
      MetricConclusion h hd a m₀ m μ ∧ WeilFrames.HasPrimitive h hd m (O : Set X) (2*μ+1) ∧
      WeilFrames.LocalChange (O : Set X) m₀ m :=
  lemma_4_1_primitive h hd hne hY hμ hO a (Line.to_thick h hd hY hk he)

end DivisorNeighborhoods.VersionSeven
