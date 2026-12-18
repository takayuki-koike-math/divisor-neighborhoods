module

public import Bridges.EdgeOverSection

/-!
# Hermitian backgrounds for the estimates before integration

This construction needs positivity and smoothness only. It does not
require closedness of the fundamental form.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Coefficients Filter Set
open scoped Topology ContDiff Manifold ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    {A : ComplexGeometry.Atlas X} {h : A.Pure n} (a : Fundamental.Metric h)
    {Y : Set X} {ψ r : X → ℝ} {x : X} {μ : ℕ}

open ANNS.ManifoldExteriorDerivative

def hermitianBackground :
    letI := h.charted
    Background (H n) X := by
  let := h.charted
  let := h.complex ∞
  let := h.real ∞
  let u := toSection a.form
  refine ⟨fun x => coordinate (h.coord x) u ∘ h.coord x,?_,?_,?_⟩
  · intro x
    have hz := (h.coord x).map_source (h.mem x)
    rw [Function.comp_apply,coordinate_section a (h.admitted x) hz]
    exact fundamental_positive (a.in_frame (h.admitted x) hz)
  · intro x
    let c := h.coord x
    have hx := h.mem x
    have hz := c.map_source hx
    have he : coordinate c u =ᶠ[𝓝 (c x)] NormalCoordinates.form (h.matrixIn a.val c) :=
      (c.open_target.eventually_mem hz).mono (fun _ hi => coordinate_section a (h.admitted x) hi)
    have hs := fundamental_smooth (a.property.2 _ (h.admitted x) _ hz)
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

theorem hermitian_diagonal (x : X) (v : H n) :
    letI := h.charted
    thetaEntry ((hermitianBackground a).coeff x x) v = OneOne.g (a.val x) v v := by
  let := h.charted
  have hx := (h.coord x).map_source (h.mem x)
  change thetaEntry (coordinate (h.coord x) (toSection a.form) (h.coord x x)) v = _
  rw [coordinate_section a (h.admitted x) hx,
    fundamental_length (a.in_frame (h.admitted x) hx).isHermitian,h.matrix_self]

theorem bounds_hermitian (C D : ℝ) :
    letI := h.charted
    letI := h.complex ∞
    SmoothAt (H n) ψ x →
      (boundsAt a ψ x C D ↔ operatorBounds (hermitianBackground a) ψ x x C D) := by
  let := h.charted
  let := h.complex ∞
  intro hs
  have hball (v : H n) : ((hermitianBackground a).length x).size x v ≤ 1 ↔
      OneOne.g (a.val x) v v ≤ 1 := by
    change Real.sqrt (thetaEntry ((hermitianBackground a).coeff x x) v) ≤ 1 ↔ _
    rw [Real.sqrt_le_one,hermitian_diagonal]
  have hd (v w : H n) : ‖levi (H n) ψ x ![v,w]‖ =
      |Cartesian.ddc (ψ ∘ (h.coord x).symm) (h.coord x x) v w| := by
    rw [levi,ddc_agrees hs.two,Complex.norm_real,Real.norm_eq_abs]
    rfl
  constructor
  · rintro ⟨hg,ht⟩
    constructor
    · intro v hv
      rw [Real.norm_eq_abs]
      exact hg v ((hball v).mp hv)
    · intro v hv
      have hv' : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
      change ‖levi (H n) ψ x v‖ ≤ D
      rw [hv',hd]
      exact ht _ _ ((hball _).mp (hv 0)) ((hball _).mp (hv 1))
  · rintro ⟨hg,ht⟩
    constructor
    · intro v hv
      have hv' := hg v ((hball _).mpr hv)
      rw [Real.norm_eq_abs] at hv'
      exact hv'
    · intro v w hv hw
      rw [← hd]
      refine ht ![v,w] ?_
      intro i
      fin_cases i
      · exact (hball _).mpr hv
      · exact (hball _).mpr hw

theorem estimates_hermitian :
    letI := h.charted
    letI := h.complex ∞
    (∀ x ∉ Y, SmoothAt (H n) ψ x) →
      (estimates a Y ψ r μ ↔ Estimates45 (hermitianBackground a) Y ψ r μ) := by
  let := h.charted
  let := h.complex ∞
  intro hs
  have hn := eventually_punctured isOpen_univ (subset_univ Y)
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => eventually_congr (hn.mono fun x hx =>
      and_congr_right fun _ => and_congr_right fun _ =>
        bounds_hermitian a _ _ (hs x hx.2))

end DivisorNeighborhoods.Lecture
