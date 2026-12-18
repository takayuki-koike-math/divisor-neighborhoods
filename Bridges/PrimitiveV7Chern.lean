module

public import Bridges.EdgeFourOne
public import Bridges.PrimitiveV7Divisor

/-!
# The normalized Chern form itself has a primitive near Y

Read the Chern form of the actual ANNS line metric as a tangent-space
section and test the smooth primitive against equations of the Weil divisor.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.WeilFrames
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

open Bidegree Bidegree.WithFrame Exterior Coefficients ANNS.ManifoldExteriorDerivative
variable (m : (line A D).data.Metric)

/-- Evaluation of the globally defined Chern form on the chosen tangent spaces. -/
def chernSection : letI := h.charted; Section (E := H n) (M := X) 2 :=
  letI := h.charted
  fun x => (realize11 (chernAt h m x)).compContinuousLinearMap (chartDifferential (H n) x)

theorem chernSection_metric (F : WeilFrames A D) :
    letI := h.charted
    letI := h.complex ∞
    ∀ R : Reference (F.frames.bundle h),
      chernSection h ((F.lineCharts h).metric R) = R.curvatureForm F.cover := by
  let := h.charted
  let := h.complex ∞
  intro R
  funext x
  rw [chernSection,Reference.curvatureForm,(F.lineCharts h).read_center R x]

theorem chernSection_reference (F : WeilFrames A D) :
    letI := h.charted
    letI := h.complex ∞
    chernSection h m = ((F.lineCharts h).reference m).curvatureForm F.cover := by
  let := h.charted
  let := h.complex ∞
  rw [← F.chernSection_metric h _]
  rw [(F.lineCharts h).metric_reference m]

/-- A single smooth (0,1)-form near Y with the ideal power and the
normalization of the proof of Lemma 4.1. -/
def HasPrimitive (O : Set X) (q : ℕ) : Prop :=
  letI := h.charted
  letI := h.complex ∞
  let F := choose A hd
  Primitive.WithOrder (supportOf A D) O F.frames.W (F.frames.equations h).w q
    (chernSection h m)

/-- The change of the fiberwise pairing has compact support in O. -/
def LocalChange (O : Set X) (m₀ m₁ : (line A D).data.Metric) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, m₁.form x = m₀.form x

theorem localChange_metric (F : WeilFrames A D) {O : Set X} :
    letI := h.charted
    letI := h.complex ∞
    ∀ R : Reference (F.frames.bundle h),
      (∃ K : Set X, IsCompact K ∧ K ⊆ O ∧
        ∀ x ∉ K, ∀ i, R.r i x = ((F.lineCharts h).reference m).r i x) →
        LocalChange O m ((F.lineCharts h).metric R) := by
  let := h.charted
  let := h.complex ∞
  rintro R ⟨K,hK,hsub,hr⟩
  refine ⟨K,hK,hsub,?_⟩
  intro x hx
  let G := F.lineCharts h
  obtain ⟨i,hi⟩ := G.cover x
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [← G.metric_reference_apply m x u v]
  change G.pair R x u v = G.pair (G.reference m) x u v
  rw [G.pair_apply _ hi,G.pair_apply _ hi,hr x hx i]

end DivisorNeighborhoods.Lecture.WeilFrames
