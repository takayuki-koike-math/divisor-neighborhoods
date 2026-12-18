module

public import Bridges.EdgeInverse

/-!
# The same curvature in every ANNS chart and frame

The frame for evaluating the Chern connection can be chosen independently
of the metric, the local equation, and the chart for the tangent space.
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

open ANNS.ManifoldExteriorDerivative

variable {c : OpenPartialHomeomorph X (H n)} {z : H n} {T : Opens X}
    (hc : A.Admits ⟨n,c⟩) (e : P.Frame T)

theorem weight_ddc (hz : z ∈ c.target) (ht : c.symm z ∈ T) (hi : c.symm z ∈ W i) :
    letI := h.charted
    let d := P.display ⟨n,c⟩ hc e
    Connection.ddc ((F.metric R).weight d ∘ c.symm) z =
      Connection.ddc (R.frameWeight i ∘ c.symm) z := by
  let := h.charted
  intro d
  let m := F.metric R
  let y := c.symm z
  let a := F.display i y
  let g := a.coefficient d 0 0 ∘ c.symm
  have hy : y ∈ d.base := ⟨c.map_target hz,ht⟩
  have hz' : z ∈ d.domain := ⟨hz,hy⟩
  have ha : y ∈ a.base := F.base hi
  have hg : AnalyticAt ℂ g z := d.analytic hz' (a.coefficient_good d 0 0 ha hy)
  have hn : g z ≠ 0 := Metric.coeff_ne a d ha hy
  have hp : 0 < (R.r i ∘ c.symm) z := R.pos _ _ hi
  have hr := smooth_entry R hc hz hi
  have he : ∀ᶠ t in 𝓝 z, (m.lengthSq d ∘ c.symm) t = (R.r i ∘ c.symm) t * ‖g t‖ ^ 2 := by
    filter_upwards [(c.continuousAt_symm hz).eventually (a.base.isOpen.eventually_mem ha),
      (c.continuousAt_symm hz).eventually ((L.isOpen i).eventually_mem hi)] with t ha' hi'
    rw [Function.comp_apply, m.lengthSq_change a d ha',F.lengthSq R hi',mul_comm]
    rfl
  have hh := Kahler.levi_log_mul (E := H n) hr.contMDiffAt hp
    (hg.contDiffAt.contMDiffAt) hn he
  exact hh

/-- Formula (149) as an equality in the actual coordinate system of the
ANNS tangent-space exterior derivative. It holds on the support as well. -/
theorem chern_coordinate (hz : z ∈ c.target) (ht : c.symm z ∈ T) :
    letI := h.charted
    let d := P.display ⟨n,c⟩ hc e
    realize n (evaluate d.domain z (((F.metric R).chernReal ⊤).val ⟨d,le_top⟩)) =
      Exterior.put (coordinate c (R.curvatureForm F.cover) z) := by
  let := h.charted
  let := h.complex ∞
  intro d
  have hz' : z ∈ d.domain := ⟨hz,c.map_target hz,ht⟩
  have ht' : AnalyticAt ℂ (chartAt (H n) (c.symm z) ∘ c.symm) z :=
    (Atlas.Pure.transition hc (h.admitted (c.symm z))).forward z ⟨hz,h.mem _⟩
  obtain ⟨i,hi⟩ := F.cover (c.symm z)
  refine (chern_realize (F.metric R) d hz').trans ?_
  exact congrArg Exterior.put ((F.weight_ddc R hc e hz ht hi).trans
    (R.curvature_coordinate F.cover (h.mem_atlas.mpr hc) hz ht' hi).symm)

theorem chern_at (hi : x ∈ W i) :
    letI := h.charted
    let d := F.display i x
    let z := h.coord x x
    realize n (evaluate d.domain z (((F.metric R).chernReal ⊤).val ⟨d,le_top⟩)) =
      Exterior.put (R.curvature F.cover x) := by
  let := h.charted
  let := h.complex ∞
  intro d z
  have hx : z ∈ d.domain := d.to_domain (F.base hi)
  have he : ∀ᶠ w in 𝓝 z, (F.metric R).weight d (d.e.symm w) =
      localFn (H n) (R.frameWeight i) x w := by
    have hu : d.e.symm z ∈ W i := by
      rw [show d.e.symm z = x from (h.coord x).left_inv (h.mem x)]
      exact hi
    filter_upwards [(d.e.continuousAt_symm hx.1).eventually
      ((L.isOpen i).eventually_mem hu)] with w hw
    exact F.weight R hw x
  rw [chern_evaluate _ d hx he]
  exact (realize_ddc (R.frameWeight_smooth hi).two).trans
    (congrArg Exterior.put (R.curvature_frame F.cover hi).symm)

end LineCharts
end DivisorNeighborhoods.Lecture
