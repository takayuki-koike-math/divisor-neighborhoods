module

public import Bridges.EdgePullback

/-!
# Restriction to the ANNS open atlas

The point chart used by ANNS on an open subset need not be the one used
by the inherited manifold instance. Identify the coordinate germs first.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Native
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {O : TopologicalSpace.Opens X}

theorem open_germ (f : X → ℝ) (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    localFn (H n) (f ∘ Subtype.val) x =ᶠ[𝓝 (h.coord x.val x.val)] localFn (H n) f x.val := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  let c := h.coord x.val
  let d := (Atlas.open_pure h O).coord x
  have hd : c x.val ∈ d.target := by
    rw [show c x.val = d x from (open_coord h x x).symm]
    exact d.map_source ((Atlas.open_pure h O).mem x)
  have hi : (d.symm (c x.val)).val ∈ c.source := by
    rw [show c x.val = d x from (open_coord h x x).symm,
      d.left_inv ((Atlas.open_pure h O).mem x)]
    exact h.mem x.val
  have hs := continuous_subtypeVal.continuousAt.comp (d.symm.continuousAt hd)
  filter_upwards [d.open_target.eventually_mem hd,
    hs.eventually (c.open_source.eventually_mem hi)] with z hz hz'
  have he : c (d.symm z).val = z := (open_coord h x (d.symm z)).symm.trans (d.right_inv hz)
  exact congrArg f ((c.left_inv hz').symm.trans (congrArg c.symm he))

theorem open_jet (f : X → ℝ) (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    (SmoothAt (H n) (f ∘ Subtype.val) x ↔ SmoothAt (H n) f x.val) ∧
      diff (H n) (f ∘ Subtype.val) x = diff (H n) f x.val ∧
      levi (H n) (f ∘ Subtype.val) x = levi (H n) f x.val := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  have he := open_germ h f x
  have hx : chartAt (H n) x x = h.coord x.val x.val := open_coord h x x
  unfold SmoothAt diff levi
  rw [hx]
  exact ⟨⟨fun hh => hh.congr_of_eventuallyEq he.symm,
    fun hh => hh.congr_of_eventuallyEq he⟩,he.fderiv_eq,Connection.ddc_congr he⟩

theorem open_matrices (f : X → ℝ) (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    SmoothAt (H n) f x.val →
      hessianMatrix n (f ∘ Subtype.val) x = hessianMatrix n f x.val ∧
      gradientMatrix n (f ∘ Subtype.val) x = gradientMatrix n f x.val := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  intro hf
  obtain ⟨hs,hg,hl⟩ := open_jet h f x
  rw [← hessian_covariant (hs.mpr hf),← hessian_covariant hf,hl]
  exact ⟨rfl,by rw [gradientMatrix,gradientMatrix,hg]⟩

end DivisorNeighborhoods.Lecture.Native
