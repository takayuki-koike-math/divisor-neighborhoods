module

public import Bridges.EdgeFrames

/-!
# Smooth Hermitian metrics on the ANNS fibers

An arbitrary display may have a different frame from those used to define
the metric. ANNS holomorphic transition coefficients give smoothness there.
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

/-- Smoothness of the frame length in every admitted chart, including
charts not chosen by the pure atlas. -/
theorem smooth_entry {a : Chart X} (ha : A.Admits a) {z : H a.dim}
    (hz : z ∈ a.e.target) (hi : a.e.symm z ∈ W i) :
    letI := h.charted
    ContDiffAt ℝ ∞ (R.r i ∘ a.e.symm) z := by
  obtain ⟨m,c⟩ := a
  have hm : m = n := (Atlas.dim_eq ha (c.map_target hz)).symm.trans (h _)
  subst m
  let := h.charted
  let := h.real ∞
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ X :=
    IsManifold.subset_maximalAtlas (h.mem_atlas.mpr ha)
  have he := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hz)
  exact ((R.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi) |>.comp z he).contDiffAt

theorem pair_smooth (a : P.Display) (j k : Fin 1) :
    ContDiffOn ℝ ∞ (fun z => F.pair R (a.e.symm z)
      (a.basisVector (a.e.symm z) j) (a.basisVector (a.e.symm z) k)) a.domain := by
  let := h.charted
  intro z hz
  obtain ⟨i,hi⟩ := F.cover (a.e.symm z)
  let y := a.e.symm z
  let d := F.display i y
  have hd (l) : ContDiffAt ℝ ∞ (d.coefficient a 0 l ∘ a.e.symm) z :=
    ((a.analytic hz (d.coefficient_good a 0 l (F.base hi) (a.from_domain hz))).contDiffAt
      (n := ∞)).restrict_scalars ℝ
  have hc := Complex.conjCLE.contDiff.contDiffAt.comp z (hd k)
  have hs := Complex.ofRealCLM.contDiff.contDiffAt.comp z (smooth_entry R a.admitted hz.1 hi)
  apply ContDiffAt.contDiffWithinAt
  apply (((hd j).mul hc).mul hs).congr_of_eventuallyEq
  filter_upwards [(a.e.continuousAt_symm hz.1).eventually ((L.isOpen i).eventually_mem hi)] with u hu
  rw [F.pair_apply R hu,← F.read hu y,← F.read hu y]
  rfl

/-- Genuine metric on the total space in the sense of ANNS III.2.20. -/
def metric : P.Metric where
  form := F.pair R
  symm := F.symmetric R
  pos := F.positive R
  smooth := F.pair_smooth R

theorem lengthSq (hi : x ∈ W i) (y : X) :
    letI := h.charted
    (F.metric R).lengthSq (F.display i y) x = R.r i x := by
  let := h.charted
  apply Complex.ofReal_injective
  rw [Metric.lengthSq_coe]
  change F.pair R x _ _ = _
  rw [F.pair_diag R hi,F.read_basis hi y]
  simp

theorem weight (hi : x ∈ W i) (y : X) :
    letI := h.charted
    (F.metric R).weight (F.display i y) x = R.frameWeight i x := by
  let := h.charted
  rw [Metric.weight,F.lengthSq R hi]
  rfl

end LineCharts
end DivisorNeighborhoods.Lecture
