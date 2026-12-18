module

public import Bridges.OpenAtlas

/-!
# Kähler neighborhoods in the ANNS sense

The positive form is given on an open ANNS atlas. Realize its
restriction to the manifold charts used in Stokes. This gives an input
for the theorems on the unmodified ambient complex manifold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open Filter Set Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterIII ComplexTangent ComplexGeometry Atlas Atlas.Pure
open ANNS.ManifoldExteriorDerivative
open Bidegree Fundamental
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {O : TopologicalSpace.Opens X}

/-- A positive form in the restricted charted space. -/
def openSection (w : PositiveForm (Atlas.open_pure h O)) :
    letI := h.charted
    Section (E := H n) (M := O) 2 :=
  letI := h.charted
  fun x => (realize11 (w.val x)).compContinuousLinearMap
    (tangentSpaceCastModel 𝓘(ℝ,H n) x).toContinuousLinearMap

theorem open_coordinate (a : Metric (Atlas.open_pure h O)) (y : O) :
    letI := h.charted
    let c := chartAt (H n) y
    ∀ z ∈ c.target, coordinate c (openSection h a.form) z =
      NormalCoordinates.form ((Atlas.open_pure h O).matrixIn a.val c) z := by
  let := h.charted
  let := h.complex ∞
  let := h.real ∞
  intro c z hz
  let g := Atlas.open_pure h O
  let x := c.symm z
  let d := g.coord x
  have ht : z ∈ (between c d).source := ⟨hz,g.mem x⟩
  have hd := g.admitted x
  have hc : (A.openAtlas O).Admits ⟨n,c⟩ := open_admitted h y
  have hc' : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ O :=
    IsManifold.chart_mem_maximalAtlas y
  have he : fderiv ℝ (between c d) z =
      (tangentSpaceCastModel 𝓘(ℝ,H n) x).toContinuousLinearMap.comp
        (ANNS.ChartTangentMaps.inverseTangent c z) := by
    have heq : (between c d : H n → H n) = chartAt (H n) x ∘ c.symm :=
      funext fun b => open_coord h x (c.symm b)
    rw [heq,← chartDifferential_eq]
    exact chart_comp_fderiv (chartAt (H n) x) (IsManifold.chart_mem_maximalAtlas x)
      c.symm (mem_chart_source _ x)
      ((ANNS.ChartTangentMaps.chart_mdifferentiable c hc').mdifferentiableAt_symm hz)
  have ht' := NormalCoordinates.form_pull (g.matrixIn a.val d)
    ((Atlas.Pure.transition hc hd).forward z ht).differentiableAt
  have hm : NormalCoordinates.form (g.matrixIn a.val c) z =
      NormalCoordinates.form (NormalCoordinates.pullMetric (g.matrixIn a.val d) (between c d)) z := by
    simp only [NormalCoordinates.form,g.matrix_change a.val hc hd ht,d]
  rw [hm,ht',← (formula_140 a d _).2.2]
  have hs : g.exteriorIn a.form.val d (between c d z) = a.form.val x :=
    g.exterior_self a.form.val x
  rw [hs,he]
  rfl

theorem open_section_kahler (w : PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler) :
    letI := h.charted
    IsKahlerSection (openSection h w) := by
  let := h.charted
  let g := Atlas.open_pure h O
  let a := w.metric
  have ha := w.kahler_iff.mp hw
  have he : a.form = w := (remark_2_6 g).apply_symm_apply _
  rw [← he]
  have hn (x : O) (z : H n) (hz : z ∈ (chartAt (H n) x).target) :
      coordinate (chartAt (H n) x) (openSection h a.form) =ᶠ[𝓝 z]
        NormalCoordinates.form (g.matrixIn a.val (chartAt (H n) x)) :=
    ((chartAt (H n) x).open_target.eventually_mem hz).mono (open_coordinate h a x)
  have hc (x : O) := hn x _ ((chartAt (H n) x).map_source (mem_chart_source _ x))
  refine ⟨?_,?_,?_⟩
  · intro x z hz
    have hs := fundamental_smooth (a.property.2 _ (open_admitted h x) z hz)
    exact (hs.congr_of_eventuallyEq (hn x z hz)).contDiffWithinAt
  · intro x
    rw [(hc x).self_of_nhds]
    exact fundamental_positive (a.in_frame (open_admitted h x)
      ((chartAt (H n) x).map_source (mem_chart_source _ x)))
  · intro x
    exact (hc x).extDeriv_eq.trans ((a.closed_iff (open_admitted h x)
      (mem_chart_source (H n) x)).mp (ha x))

/-- Only the open set O containing Y needs to be Kähler. -/
def HasKahlerNeighborhood (Y : Set X) : Prop :=
  ∃ O : TopologicalSpace.Opens X, Y ⊆ O ∧
    ∃ w : PositiveForm (Atlas.open_pure h O), w.Kahler

theorem HasKahlerNeighborhood.realize [SigmaCompactSpace X] {Y : Set X}
    (hk : HasKahlerNeighborhood h Y) :
    letI := h.charted
    letI := h.complex ∞
    ∃ O : TopologicalSpace.Opens X, Y ⊆ O ∧ Nonempty (Kahler.Form (H n) O) := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨O,hO,w,hw⟩ := hk
  have : SigmaCompactSpace O := VersionSeven.domain_sigma (H n) O.isOpen
  exact ⟨O,hO,⟨((open_section_kahler h w hw).realize).choose⟩⟩

end DivisorNeighborhoods.Lecture
