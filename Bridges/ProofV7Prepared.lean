module

public import Bridges.PrimitiveV7Over
public import Bridges.EdgeOverPicard

/-!
# One metric for every reference radius on the open manifold

The correction and the primitive can be chosen before the reference
radius in the growth estimate. Constants may depend on the radius.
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

def Prepared (a : Fundamental.Metric (Atlas.open_pure h O))
    (m : (lineOver A D O).data.Metric) (μ : ℕ) : Prop :=
  let g := Atlas.open_pure h O
  letI := g.charted
  let P := (lineOver A D O).data
  HasPrimitiveOver h O hd m (2*μ+1) ∧
  (∀ x : O, x.val ∈ supportOf A D → chernAt g m x = 0) ∧
  (∀ x : O, x.val ∉ supportOf A D → chernAt g m x = ddcu n (weightOver O hd m) x) ∧
  ∀ m₀ : P.Metric, smallOver h hd a m₀ m μ ∧
    estimates a (Shrink.inside O (supportOf A D)) (weightOver O hd m) (radiusOver O hd m₀) μ ∧
    (∀ T : TopologicalSpace.Opens O, m.realClass T = m₀.realClass T) ∧
    (∀ T : TopologicalSpace.Opens O, P.realD T 1 (m₀.realPrimitive m T) =
      m.chernReal T - m₀.chernReal T)

theorem prepare_over (hne : D ≠ 0) (hY : IsCompact (supportOf A D))
    (hμ : 0 < μ) (hO : supportOf A D ⊆ O) (a : Fundamental.Metric (Atlas.open_pure h O))
    (he : Line.classThick A D (2*μ) ∈ Line.unitaryThickClasses h hd (2*μ)) :
    ∃ m : (lineOver A D O).data.Metric, Prepared h hd a m μ := by
  let F := WeilFrames.choose A hd
  obtain ⟨⟨r₀⟩,hex⟩ := lemma_4_1_primitive h hd hne hY hμ hO a he
  obtain ⟨r,hr,hp,_⟩ := hex r₀
  let m := F.restrictMetric h O r
  refine ⟨m,restrict_primitive h O hd r hp,?_,fun _ hx => chern_over h O hd m hx,?_⟩
  · exact fun x hx => (F.restrict_chern h O r x).trans (hr.2.2.1 _ hx)
  intro m₀
  have hs : smallOver h hd a m₀ m μ :=
    change_reference h O hd a (F.restrictMetric h O r₀) m₀ m hY hO
      ((F.small_restrict h O a r₀ r).mpr hr.2.1)
  exact ⟨hs,(smallOver_iff h O hd m a m₀ hY hO).mp hs,m₀.mini_2_21 m,m₀.exact_difference m⟩

end DivisorNeighborhoods.VersionSeven
