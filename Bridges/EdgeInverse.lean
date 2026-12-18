module

public import Bridges.EdgeHermitian

/-!
# Reading an arbitrary ANNS metric

All constructions are inverse on the actual fibers. The coefficients of
a Reference outside their specified frame domains are never used.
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

open Bundle
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H 1) V)]
  {P : HolBundle.Presentation A V 1} {n : ℕ} {h : A.Pure n}
variable {J : Type} {W : J → Set X}

namespace LineCharts

variable {L : letI := h.charted; Flat.LineCocycle (E := H n) W}
  (F : LineCharts h P L) (R : letI := h.charted; Reference L)
  {x : X} {i : J}

variable (m : P.Metric)

theorem length_smooth (i : J) (hi : x ∈ W i) :
    letI := h.charted
    ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (fun y => m.lengthSq (F.display i y) y) x := by
  let := h.charted
  let := h.real ∞
  let d := F.display i x
  have hx : x ∈ d.base := F.base hi
  have hs : ContDiffAt ℝ ∞ (m.lengthSq d ∘ (chartAt (H n) x).symm)
      (chartAt (H n) x x) :=
    (m.smooth_lengthSq d).contDiffAt (d.domain.isOpen.mem_nhds (d.to_domain hx))
  have ht := (chartAt (H n) x).open_source.mem_nhds (mem_chart_source (H n) x)
  apply (hs.contMDiffAt.comp x (contMDiffOn_chart.contMDiffAt ht)).congr_of_eventuallyEq
  filter_upwards [ht] with y hy
  rw [Function.comp_apply,Function.comp_apply,(chartAt (H n) x).left_inv hy]
  rfl

def reference : letI := h.charted; Reference L := by
  let := h.charted
  refine ⟨fun i x => m.lengthSq (F.display i x) x,
    fun _ _ hi => m.lengthSq_pos _ (F.base hi),
    fun i _ hi => (F.length_smooth m i hi).contMDiffWithinAt,?_⟩
  intro i j x hx
  have hc : (F.display i x).coefficient (F.display j x) 0 0 x = L.g i j x := by
    change (F.display i x).frame.read x ((F.display j x).basisVector x 0) 0 = _
    rw [F.read hx.1 x,F.transition i j x hx,F.read_basis hx.2, mul_one]
  rw [m.lengthSq_change _ _ (F.base hx.1),hc,mul_comm]

theorem reference_metric (hi : x ∈ W i) :
    letI := h.charted
    (F.reference (F.metric R)).r i x = R.r i x :=
  F.lengthSq R hi x

theorem metric_reference_apply (x : X) (u v : V x) :
    (F.metric (F.reference m)).form x u v = m.form x u v := by
  let := h.charted
  obtain ⟨i,hi⟩ := F.cover x
  change F.pair (F.reference m) x u v = _
  rw [F.pair_apply _ hi,m.pair_line _ (F.base hi),F.read hi,F.read hi]
  rfl

theorem form_ext {m₁ m₂ : P.Metric} (he : m₁.form = m₂.form) : m₁ = m₂ := by
  cases m₁
  cases m₂
  cases he
  rfl

theorem metric_reference : F.metric (F.reference m) = m := by
  have he : (F.metric (F.reference m)).form = m.form := by
    funext x
    exact LinearMap.ext fun u => LinearMap.ext fun v => F.metric_reference_apply m x u v
  exact form_ext he

theorem metric_eq_iff {R' : letI := h.charted; Reference L} :
    letI := h.charted
    F.metric R = F.metric R' ↔ ∀ i, ∀ x ∈ W i, R.r i x = R'.r i x := by
  let := h.charted
  constructor
  · intro he i x hx
    rw [← F.lengthSq R hx x,← F.lengthSq R' hx x,he]
  intro he
  have hh : (F.metric R).form = (F.metric R').form := by
    funext x
    obtain ⟨i,hi⟩ := F.cover x
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change F.pair R x u v = F.pair R' x u v
    rw [F.pair_apply R hi,F.pair_apply R' hi,he i x hi]
  exact form_ext hh

end LineCharts
end DivisorNeighborhoods.Lecture
