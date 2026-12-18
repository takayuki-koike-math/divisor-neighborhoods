module

public import Bridges.LectureMetric
public import ANNS.ChapterIII.KahlerCondition
public import ANNS.ChapterIII.IntrinsicHermitian

/-!
# Kähler metrics from ANNS III.2.6

On a pure-dimensional ANNS atlas we use its charted space. The actual
pointwise evaluation of the positive form is unchanged. This identifies
the lecture's Kähler condition with the one used to construct LocalForms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ManifoldExteriorDerivative
open Bidegree Fundamental Atlas.Pure
open Kahler Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {h : A.Pure n}
    {c : OpenPartialHomeomorph X (H n)} {z : H n}

def toSection (w : PositiveForm h) :
    letI := h.charted
    Section (E := H n) (M := X) 2 :=
  letI := h.charted
  fun x => (realize11 (w.val x)).compContinuousLinearMap
    (tangentSpaceCastModel 𝓘(ℝ,H n) x).toContinuousLinearMap

theorem section_evaluate (w : PositiveForm h) (x : X) :
    letI := h.charted
    ∀ u v : TangentSpace 𝓘(ℝ,H n) x, toSection w x ![u,v] = w.evaluate x u v := by
  let := h.charted
  intro u v
  apply congrArg (realize11 (w.val x))
  funext i
  fin_cases i <;> rfl

theorem section_length (a : Metric h) (x : X) :
    letI := h.charted
    ∀ u v : TangentSpace 𝓘(ℝ,H n) x,
      toSection a.form x ![u,h.complexStructure x v] = Complex.ofReal (a.realPair x u v) := by
  let := h.charted
  exact fun u v => (section_evaluate a.form x _ _).trans (a.realPair_eq x u v).symm

/-- The fundamental form in any admitted chart, at every point of the target. -/
theorem coordinate_section (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    coordinate c (toSection a.form) z = NormalCoordinates.form (h.matrixIn a.val c) z := by
  let := h.charted
  let := h.complex ∞
  let := h.real ∞
  let x := c.symm z
  let d := h.coord x
  have ht : z ∈ (between c d).source := ⟨hz,h.mem x⟩
  have hd := h.admitted x
  have hc' : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ X :=
    IsManifold.subset_maximalAtlas ((h.mem_atlas).mpr hc)
  have he : fderiv ℝ (between c d) z =
      (tangentSpaceCastModel 𝓘(ℝ,H n) x).toContinuousLinearMap.comp
        (ANNS.ChartTangentMaps.inverseTangent c z) := by
    rw [← chartDifferential_eq]
    exact chart_comp_fderiv d (IsManifold.chart_mem_maximalAtlas x) c.symm (h.mem x)
      ((ANNS.ChartTangentMaps.chart_mdifferentiable c hc').mdifferentiableAt_symm hz)
  have ht' := NormalCoordinates.form_pull (h.matrixIn a.val d)
    ((Atlas.Pure.transition hc hd).forward z ht).differentiableAt
  have hm : NormalCoordinates.form (h.matrixIn a.val c) z =
      NormalCoordinates.form (NormalCoordinates.pullMetric (h.matrixIn a.val d) (between c d)) z := by
    simp only [NormalCoordinates.form,h.matrix_change a.val hc hd ht,d]
  rw [hm,ht',← (formula_140 a d _).2.2]
  have hs : h.exteriorIn a.form.val d (between c d z) = a.form.val x :=
    h.exterior_self a.form.val x
  rw [hs,he]
  rfl

theorem coordinate_near (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    coordinate c (toSection a.form) =ᶠ[𝓝 z] NormalCoordinates.form (h.matrixIn a.val c) :=
  (c.open_target.eventually_mem hz).mono fun _ hy => coordinate_section a hc hy

theorem kahler_iff (a : Metric h) :
    letI := h.charted
    a.Kahler ↔ IsKahlerSection (toSection a.form) := by
  let := h.charted
  have he (x : X) := coordinate_near a (h.admitted x) ((h.coord x).map_source (h.mem x))
  constructor
  · intro ha
    refine ⟨?_,?_,?_⟩
    · intro x y hy
      have hs := fundamental_smooth (a.property.2 (h.coord x) (h.admitted x) y hy)
      exact (hs.congr_of_eventuallyEq (coordinate_near a (h.admitted x) hy)).contDiffWithinAt
    · intro x
      change Kahler.Positive (coordinate (h.coord x) (toSection a.form) (h.coord x x))
      rw [(he x).self_of_nhds]
      exact fundamental_positive (a.in_frame (h.admitted x) ((h.coord x).map_source (h.mem x)))
    · intro x
      exact (he x).extDeriv_eq.trans ((a.at_point_iff x).mp (ha x))
  · intro hw x
    exact (a.at_point_iff x).mpr ((he x).extDeriv_eq.symm.trans (hw.closed x))

theorem positive_kahler_iff (w : PositiveForm h) :
    letI := h.charted
    w.Kahler ↔ IsKahlerSection (toSection w) := by
  let := h.charted
  have he : w.metric.form = w := (remark_2_6 h).apply_symm_apply _
  rw [w.kahler_iff,kahler_iff,he]

variable [SigmaCompactSpace X]

theorem realize_kahler (w : PositiveForm h) (hw : w.Kahler) :
    letI := h.charted
    letI := h.complex ∞
    ∃ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection w := by
  let := h.charted
  let := h.complex ∞
  exact ((positive_kahler_iff w).mp hw).realize

end DivisorNeighborhoods.Lecture
