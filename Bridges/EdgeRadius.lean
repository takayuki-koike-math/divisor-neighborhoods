module

public import Bridges.EdgeWeil
public import Bridges.EdgeCenter
public import Bridges.LectureGrowth

/-!
# Norm of the ANNS canonical section and its curvature

All quantities in the public interface depend only on the original
Cartier line, its canonical section and the ANNS metric.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Ueda Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

open ANNS.ChapterII.Ringed LocalEquation
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D)

open Cartier.Twist

/-- The value of the global ANNS section, independently of a local equation. -/
def canonicalAt (A : ComplexGeometry.Atlas X) {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) (x : X) : (line A D).V x :=
  (line A D).data.predicate.ev (bundleSection (twist A D)
    ((Cartier.Twist.proposition_2_65 A.manifold D).2.2.1.mpr hd)) ⟨x,trivial⟩

def sectionRadius (hd : Weil.Effective D) (m : (line A D).data.Metric) (x : X) : ℝ :=
  Real.sqrt (m.form x (canonicalAt A hd x) (canonicalAt A hd x)).re

def logNorm (hd : Weil.Effective D) (m : (line A D).data.Metric) (x : X) : ℝ :=
  -Real.log (sectionRadius hd m x ^ 2)

theorem norm_global (h : A.Pure n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ R : Reference (F.frames.bundle h), ∀ x,
      ((F.lineCharts h).metric R).form x (canonicalAt A F.effective x) (canonicalAt A F.effective x) =
        ((R.radius F.cover (F.frames.equations h) x ^ 2 : ℝ) : ℂ) := by
  let := h.charted
  let := h.complex ∞
  intro R x
  exact F.norm_section h R x ⟨x,F.mem x⟩

theorem section_radius (h : A.Pure n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ R : Reference (F.frames.bundle h),
      sectionRadius F.effective ((F.lineCharts h).metric R) = R.radius F.cover (F.frames.equations h) := by
  let := h.charted
  let := h.complex ∞
  intro R
  funext x
  rw [sectionRadius,F.norm_global h R, Complex.ofReal_re,Real.sqrt_sq]
  exact (R.metric F.cover).metricNorm_nonneg _ _

theorem section_radius_reference (h : A.Pure n) (m : (line A D).data.Metric) :
    letI := h.charted
    letI := h.complex ∞
    sectionRadius F.effective m =
      ((F.lineCharts h).reference m).radius F.cover (F.frames.equations h) := by
  let := h.charted
  let := h.complex ∞
  have he := F.section_radius h ((F.lineCharts h).reference m)
  rwa [LineCharts.metric_reference] at he

theorem canonical_coordinates (i : X) {x : X} (hi : x ∈ F.base i) :
    (line A D).data.read (F.localEq i).chart x (canonicalAt A F.effective x) 0 =
      F.frames.w i x :=
  F.canonical_value i le_rfl ⟨x,hi⟩

theorem canonical_zero (A : ComplexGeometry.Atlas X) {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) (x : X) :
    canonicalAt A hd x = 0 ↔ x ∈ supportOf A D := by
  let F := choose A hd
  have hx := F.mem x
  have he := F.canonical_coordinates x hx
  change canonicalAt A F.effective x = 0 ↔ x ∈ Weil.support D
  rw [F.frames.zeros x hx,← he]
  constructor
  · intro hz
    rw [hz,map_zero]
    rfl
  · intro ht
    apply ((line A D).data.frameEquiv (F.localEq x).chart x hx).injective
    rw [map_zero]
    funext j
    fin_cases j
    exact ht

end WeilFrames
end DivisorNeighborhoods.Lecture
