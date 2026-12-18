module

public import Bridges.OpenKahler
public import Bridges.LectureBounds

/-!
# Measuring the metric on an arbitrary Hermitian neighborhood

Closedness is only used later, in the integrations by parts. The
point charts of the open ANNS atlas and the open submanifold have the
same forward coordinates. Their inverses have the same germ.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open Filter Set Kahler Coefficients
open scoped Topology Manifold ContDiff ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterIII ComplexTangent ComplexGeometry Atlas Atlas.Pure
open ANNS.ManifoldExteriorDerivative
open Bidegree Fundamental
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {O : TopologicalSpace.Opens X}


variable (a : Metric (Atlas.open_pure h O))

/-- Read the metric in the chart in which the ambient jet estimates
are made. No coordinate change remains at its center. -/
theorem open_at_center (x : O) :
    letI := h.charted
    coordinate (chartAt (H n) x) (openSection h a.form) (chartAt (H n) x x) =
      NormalCoordinates.form (fun _ : H n => a.val x) 0 := by
  let := h.charted
  let := h.complex ∞
  have e := restore_section (openSection h a.form) x
  rw [chartDifferential_eq] at e
  have ht : coordinate (chartAt (H n) x) (openSection h a.form)
      (chartAt (H n) x x) = realize11 (a.form.val x) := by
    ext v
    exact congrArg (fun d => d v) e
  rw [ht]
  exact realize11_ppForm (fun _ : H n => a.val x) 0

/-- Metric for chart estimates. No closed form and no integration
atlas is needed here. -/
def openBackground :
    letI := h.charted
    Background (H n) O := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H n) ∞ O := Gluing.real_manifold (H n) O
  let u := openSection h a.form
  refine ⟨fun x => coordinate (chartAt (H n) x) u ∘ chartAt (H n) x,?_,?_,?_⟩
  · intro x
    rw [Function.comp_apply,open_at_center h a]
    exact fundamental_positive (a.property.1 x)
  · intro x
    let c := chartAt (H n) x
    have hx := mem_chart_source (H n) x
    have hz := c.map_source hx
    have he : coordinate c u =ᶠ[𝓝 (c x)]
        NormalCoordinates.form ((Atlas.open_pure h O).matrixIn a.val c) :=
      (c.open_target.eventually_mem hz).mono (open_coordinate h a x)
    have hs := fundamental_smooth (a.property.2 _ (open_admitted h x) _ hz)
    exact (hs.congr_of_eventuallyEq he).continuousAt.comp (c.continuousAt hx)
  intro z y hz
  let c := chartAt (H n) z
  let d := chartAt (H n) y
  have hs := mem_chart_source (H n) z
  have hi : c.symm (c z) = z := c.left_inv hs
  have ht : c z ∈ (c.symm.trans d).source := ⟨c.map_source hs,by
    change c.symm (c z) ∈ d.source
    rwa [hi]⟩
  have e := coordinate_transition c d (IsManifold.chart_mem_maximalAtlas z)
    (IsManifold.chart_mem_maximalAtlas y) u ht
  rw [show (c.symm.trans d) (c z) = d z from congrArg d hi] at e
  exact e

theorem open_unit_ball (x : O) (v : H n) :
    letI := h.charted
    ((openBackground h a).length x).size x v ≤ 1 ↔ OneOne.g (a.val x) v v ≤ 1 := by
  let := h.charted
  change Real.sqrt (thetaEntry (coordinate (chartAt (H n) x) (openSection h a.form)
    (chartAt (H n) x x)) v) ≤ 1 ↔ _
  rw [Real.sqrt_le_one,open_at_center h a,fundamental_length (a.property.1 x).isHermitian]

theorem open_localFn (x : O) (f : O → ℝ) :
    letI := h.charted
    localFn (H n) f x =ᶠ[𝓝 (chartAt (H n) x x)] f ∘ ((Atlas.open_pure h O).coord x).symm := by
  let := h.charted
  let c := chartAt (H n) x
  let d := (Atlas.open_pure h O).coord x
  have hz := c.map_source (mem_chart_source (H n) x)
  have hi : c.symm (c x) ∈ d.source := by
    rw [c.left_inv (mem_chart_source _ x)]
    exact (Atlas.open_pure h O).mem x
  filter_upwards [c.open_target.eventually_mem hz,
    (c.symm.continuousAt hz).eventually (d.open_source.eventually_mem hi)] with z h₁ h₂
  have he : d (c.symm z) = z := (open_coord h x (c.symm z)).trans (c.right_inv h₁)
  exact congrArg f ((d.left_inv h₂).symm.trans (congrArg d.symm he))

end DivisorNeighborhoods.Lecture
