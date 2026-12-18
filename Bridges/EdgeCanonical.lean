module

public import Bridges.EdgeFiber

/-!
# The canonical section and its curvature matrix

All norms and potentials here use the global ANNS section of the effective
Cartier divisor, including on non-reduced and singular divisors.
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
open ANNS.HermitianMetric ANNS.ChapterII.Ringed
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (h : A.Pure n) (hd : Weil.Effective D) (m : (line A D).data.Metric)

theorem canonical_continuous (A : ComplexGeometry.Atlas X) {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) :
    Continuous (fun x => (⟨x,canonicalAt A hd x⟩ : TotalSpace (H 1) (line A D).V)) := by
  have hs := (line A D).data.ev_section (Cartier.Twist.bundleSection (twist A D)
    ((Cartier.Twist.proposition_2_65 A.manifold D).2.2.1.mpr hd))
  unfold HolBundle.Presentation.IsSection at hs
  have hi : Continuous (fun x : X => (⟨x,trivial⟩ : ↥(⊤ : Opens X))) :=
    continuous_id.subtype_mk _
  exact hs.continuous.comp hi

theorem support_eq (A : ComplexGeometry.Atlas X) {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) :
    supportOf A D = {z | canonicalAt A hd z = 0} :=
  Set.ext fun x => (canonical_zero A hd x).symm

abbrev fiberMetric :
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    ContinuousMetric (H 1) (line A D).V :=
  Native.continuousMetric (line A D).data m

theorem radius_native :
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    Metric.radius (fiberMetric m) (canonicalAt A hd) id = sectionRadius hd m :=
  rfl

theorem potential_native :
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    potential (fiberMetric m) (canonicalAt A hd) = logNorm hd m :=
  rfl

/-- The matrix used for the weight in (4.11)–(4.16). -/
def chernMatrix (h : A.Pure n) (m : (line A D).data.Metric) (x : X) :=
  matrix11 (chernAt h m x)

theorem hessian_chern {x : X} (hx : x ∉ supportOf A D) :
    letI := h.charted
    hessianMatrix n (logNorm hd m) x = chernMatrix h m x := by
  let := h.charted
  rw [chernMatrix,chern_weight h m hd hx,ddcu,levi_matrix]
  rfl

variable {U : Set X}

theorem canonical_region (ho : IsOpen U) (hy : supportOf A D ⊆ U)
    (hK : IsCompact (closure U)) :
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    Region (canonicalAt A hd) (Subtype.val : ↥(U \ supportOf A D) → X) (closure U) := by
  let := Native.group (line A D).data
  let := Native.normed (line A D).data
  refine ⟨Topology.IsEmbedding.subtypeVal,?_,?_,hK,fun x => subset_closure x.property.1⟩
  · exact fun x hx => x.property.2 ((canonical_zero A hd x.val).mp hx)
  · rw [← support_eq A hd,Subtype.range_val,union_sdiff_self,union_eq_self_of_subset_left hy]
    exact ho

/-- On the punctured domain the full input to the coefficient estimates
comes from a condition on complex lines for the smooth Chern form. -/
theorem small_native {μ : ℕ} (m₀ : (line A D).data.Metric) (a : Fundamental.Metric h)
    (hY : IsCompact (supportOf A D)) (ho : IsOpen U) (hy : supportOf A D ⊆ U)
    (hK : IsCompact (closure U)) (hs : smallChern h hd a m₀ m μ) :
    letI := h.charted
    letI := h.complex ∞
    letI := Native.group (line A D).data
    letI := Native.normed (line A D).data
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      SmallMetric Ω.toBackground (fiberMetric m) (fiberMetric m₀) (canonicalAt A hd)
        (Subtype.val : ↥(U \ supportOf A D) → X) μ := by
  let := h.charted
  let := h.complex ∞
  let := Native.group (line A D).data
  let := Native.normed (line A D).data
  intro Ω he
  have r := canonical_region hd ho hy hK
  let F := choose A hd
  have hc := (F.smallChern_iff h m₀ m a Ω he).mp hs
  have hb := ((Reference.estimates_iff_curvature F.cover Ω.toBackground
    (F.frames.equations h) ((F.lineCharts h).reference m₀)
      ((F.lineCharts h).reference m) hY).mpr hc).bounds
  apply (centered_iff (g := fiberMetric m) (h := fiberMetric m₀) Ω.toBackground r
      (fun x => weight_regular h m hd x.property.2)).mpr
  rw [← support_eq A hd,potential_native,radius_native]
  rw [← F.log_reference h m,← F.section_radius_reference h m₀] at hb
  exact hb

end WeilFrames
end DivisorNeighborhoods.Lecture
