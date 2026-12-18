module

public import Bridges.EdgeBound

/-!
# Lemma 4.1 on the ANNS Cartier line

The finite extension hypothesis is a membership assertion in the Picard
group of the thickening. The output is a Hermitian metric on the original
ANNS holomorphic bundle, with the normalized curvature computed from its
Chern connection.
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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


/-- Geometric metric output common to the finite-order constructions.
The last two identities describe the actual ANNS real de Rham class and
a primitive for the change of its representative. -/
def MetricConclusion {O : TopologicalSpace.Opens X}
    (a : Fundamental.Metric (Atlas.open_pure h O)) (m₀ m : (WeilFrames.line A D).data.Metric)
    (μ : ℕ) : Prop :=
  letI := h.charted
  estimates a (Shrink.inside O (supportOf A D))
      (logNorm hd m ∘ Subtype.val) (sectionRadius hd m₀ ∘ Subtype.val) μ ∧
  smallOn h hd a m₀ m μ ∧
  (∀ x ∈ supportOf A D, chernAt h m x = 0) ∧
  (∀ x ∉ supportOf A D, chernAt h m x = ddcu n (logNorm hd m) x) ∧
  (∀ T : TopologicalSpace.Opens X, m.realClass T = m₀.realClass T) ∧
  (∀ T : TopologicalSpace.Opens X, (WeilFrames.line A D).data.realD T 1
    (m₀.realPrimitive m T) = m.chernReal T - m₀.chernReal T)

theorem metricConclusion_of_estimates (hY : IsCompact (supportOf A D))
    {μ : ℕ} (hμ : 0 < μ) {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    (a : Fundamental.Metric (Atlas.open_pure h O)) (m₀ m : (WeilFrames.line A D).data.Metric)
    (he : estimates a (Shrink.inside O (supportOf A D))
      (logNorm hd m ∘ Subtype.val) (sectionRadius hd m₀ ∘ Subtype.val) μ) :
    MetricConclusion h hd a m₀ m μ := by
  have hs := ((WeilFrames.choose A hd).smallOn_iff h m₀ m a hY hO).mpr he
  exact ⟨he,hs,smallOn_zero h m₀ m a hμ hO hs,fun _ hx => chern_weight h m hd hx,
    m₀.mini_2_21 m, m₀.exact_difference m⟩

/-- A single finite Picard condition suffices. There is no closedness
condition on the background used to test the norm in Lemma 4.1. -/
theorem lemma_4_1_chern (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ} (hμ : 0 < μ)
    {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    (a : Fundamental.Metric (Atlas.open_pure h O))
    (he : let k := Ideals.orderFor (mMax D hY) μ
          Line.classOn A D k ∈ Line.unitaryClasses h (supportAnalytic A D) k) :
    let P := (WeilFrames.line A D).data
    Nonempty P.Metric ∧ ∀ m₀ : P.Metric, ∃ m : P.Metric, MetricConclusion h hd a m₀ m μ := by
  let := h.charted
  let := h.complex ∞
  intro P
  refine ⟨P.metric_exists_countable,?_⟩
  intro m₀
  let F := WeilFrames.choose A hd
  let R₀ := (F.lineCharts h).reference m₀
  obtain ⟨R,hr⟩ := lemma_4_1_cartier h hd hne hY hμ hO a he R₀
  refine ⟨(F.lineCharts h).metric R,metricConclusion_of_estimates h hd hY hμ hO a m₀ _ ?_⟩
  rw [show logNorm hd ((F.lineCharts h).metric R) = _ from F.log_metric h R,
    show sectionRadius hd m₀ = _ from F.section_radius_reference h m₀]
  exact hr

end DivisorNeighborhoods.VersionSeven
