module

public import Bridges.EdgeCharts

/-!
# Reading the normalized Chern form in the ANNS exterior algebra

Use the bundle's own cover for the evaluation and prove independence of
the frame. Neither the cocycle for the divisor nor a choice of equations
occurs in the definition of the curvature to be tested.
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

open ANNS.ManifoldExteriorDerivative Exterior Coefficients

def chernIn (h : A.Pure n) (m : P.Metric) (x : X) {T : Opens X} (e : P.Frame T) : Alg n :=
  let d := P.display ⟨n,h.coord x⟩ (h.admitted x) e
  evaluate d.domain (h.coord x x) ((m.chernReal ⊤).val ⟨d,le_top⟩)

def chernAt (h : A.Pure n) (m : P.Metric) (x : X) : Alg n :=
  chernIn h m x (P.localFrame (P.cover x).choose)

theorem chernIn_type (h : A.Pure n) (m : P.Metric) (x : X) {T : Opens X}
    (e : P.Frame T) (ht : x ∈ T) : ofType 1 1 (chernIn h m x e) := by
  let d := P.display ⟨n,h.coord x⟩ (h.admitted x) e
  have hx : h.coord x x ∈ d.domain := d.to_domain ⟨h.mem x,ht⟩
  have he := chern_evaluate m d hx (f := m.weight d ∘ d.e.symm) (.of_forall fun _ => rfl)
  rw [show chernIn h m x e = complexLevi (m.weight d ∘ d.e.symm) (h.coord x x) from he]
  exact ofType_iff.mpr (complexLevi_mem _ _)

theorem chernAt_type (h : A.Pure n) (m : P.Metric) (x : X) : ofType 1 1 (chernAt h m x) :=
  chernIn_type h m x _ (P.cover x).choose_spec

namespace LineCharts

variable {L : letI := h.charted; Flat.LineCocycle (E := H n) W}
  (F : LineCharts h P L) (R : letI := h.charted; Reference L)
  {x : X} {i : J} {T : Opens X}

theorem read_chern (e : P.Frame T) (ht : x ∈ T) :
    letI := h.charted
    realize11 (chernIn h (F.metric R) x e) = R.curvature F.cover x := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨i,hi⟩ := F.cover x
  have hx := h.mem x
  have he := (h.coord x).left_inv hx
  have hz := (h.coord x).map_source hx
  have hh := F.chern_coordinate R (h.admitted x) e hz (he.symm ▸ ht)
  have hi' : (h.coord x).symm (h.coord x x) ∈ W i := he.symm ▸ hi
  have ha : coordinate (h.coord x) (R.curvatureForm F.cover) (h.coord x x) =
      R.curvature F.cover x :=
    (R.curvature_near F.cover x hz hi').self_of_nhds.trans (R.curvature_frame F.cover hi).symm
  apply put_injective
  exact (realize_type11 (chernIn_type h (F.metric R) x e ht)).symm.trans
    (hh.trans (congrArg put ha))

theorem read_center (x : X) :
    letI := h.charted
    realize11 (chernAt h (F.metric R) x) = R.curvature F.cover x :=
  F.read_chern R _ (P.cover x).choose_spec

theorem read_reference (m : P.Metric) (x : X) :
    letI := h.charted
    realize11 (chernAt h m x) = (F.reference m).curvature F.cover x := by
  have he := F.read_center (F.reference m) x
  rwa [F.metric_reference m] at he

include F in
theorem independent (m : P.Metric) (e : P.Frame T) (ht : x ∈ T) :
    chernIn h m x e = chernAt h m x := by
  have hc := F.read_chern (F.reference m) e ht
  rw [F.metric_reference m] at hc
  have h₁ := chernIn_type h m x e ht
  have h₂ := chernAt_type h m x
  have hs := ofType_iff.mpr (Submodule.sub_mem _ (ofType_iff.mp h₁) (ofType_iff.mp h₂))
  apply sub_eq_zero.mp
  apply (realize11_zero_iff hs).mp
  apply put_injective
  rw [← realize_type11 hs,map_sub,realize_type11 h₁,realize_type11 h₂,hc,F.read_reference m,
    sub_self,map_zero]

end LineCharts
end DivisorNeighborhoods.Lecture
