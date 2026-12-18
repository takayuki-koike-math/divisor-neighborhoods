module

public import Bridges.EdgeLocalFrames

/-!
# The canonical radius and normalized Chern form over an open set

The metric on the ANNS pullback is arbitrary. In particular it need not
be obtained by restriction from a global metric on X.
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
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

open Bundle
open ANNS.HermitianMetric ANNS.ChapterII.Ringed
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D) (h : A.Pure n) (O : Opens X)


variable (hd : Weil.Effective D) (m : (lineOver A D O).data.Metric)

def radiusOver (x : O) : ℝ := Real.sqrt (m.form x (sectionOver hd O x) (sectionOver hd O x)).re

def weightOver (x : O) : ℝ := -Real.log (radiusOver O hd m x ^ 2)

theorem radius_restrict (m₀ : (line A D).data.Metric) :
    radiusOver O F.effective (F.restrictMetric h O m₀) = sectionRadius F.effective m₀ ∘ Subtype.val := by
  funext x
  rw [radiusOver,F.restrictMetric_apply h O]
  rfl

theorem radius_local :
    letI := (Atlas.open_pure h O).charted
    letI := (Atlas.open_pure h O).complex ∞
    let R := (F.openLineCharts h O).reference m
    radiusOver O F.effective m = R.radius (F.localCover h O) (F.localEquations h O) := by
  let := (Atlas.open_pure h O).charted
  let := (Atlas.open_pure h O).complex ∞
  intro R
  let G := F.localEquations h O
  let L := F.openLineCharts h O
  funext x
  obtain ⟨i,hi⟩ := F.localCover h O x
  let v := sectionOver F.effective O x
  have ht : m.form x v v = ((R.radius (F.localCover h O) G x ^ 2 : ℝ) : ℂ) := by
    have hh := L.metric_reference_apply m x v v
    refine hh.symm.trans ((L.pair_diag R hi v).trans ?_)
    rw [R.radius_sq _ G hi]
    rw [F.section_coordinates h O i hi,mul_comm]
  rw [radiusOver,ht,Complex.ofReal_re,Real.sqrt_sq]
  exact (R.metric (F.localCover h O)).metricNorm_nonneg _ _

theorem weight_local :
    letI := (Atlas.open_pure h O).charted
    letI := (Atlas.open_pure h O).complex ∞
    weightOver O F.effective m =
      ((F.openLineCharts h O).reference m).weight (F.localCover h O) (F.localEquations h O) := by
  let := (Atlas.open_pure h O).charted
  let := (Atlas.open_pure h O).complex ∞
  unfold weightOver
  rw [F.radius_local h O m]
  rfl

theorem smooth_over {x : O} (hx : x.val ∉ supportOf A D) :
    letI := (Atlas.open_pure h O).charted
    SmoothAt (H n) (weightOver O hd m) x := by
  let := (Atlas.open_pure h O).charted
  let := (Atlas.open_pure h O).complex ∞
  rw [show weightOver O hd m = _ from (choose A hd).weight_local h O m]
  exact Reference.weight_smooth _ _ _ hx

theorem curvature_over {x : O} (hx : x.val ∉ supportOf A D) :
    letI := (Atlas.open_pure h O).charted
    realize11 (chernAt (Atlas.open_pure h O) m x) = levi (H n) (weightOver O hd m) x := by
  let := (Atlas.open_pure h O).charted
  let := (Atlas.open_pure h O).complex ∞
  let G := choose A hd
  rw [show weightOver O hd m = _ from G.weight_local h O m]
  exact ((G.openLineCharts h O).read_reference m x).trans (Reference.curvature_off _ _ _ hx)

open Exterior Coefficients

theorem chern_over {x : O} (hx : x.val ∉ supportOf A D) :
    letI := (Atlas.open_pure h O).charted
    chernAt (Atlas.open_pure h O) m x = ddcu n (weightOver O hd m) x := by
  let := (Atlas.open_pure h O).charted
  have hs := smooth_over h O hd m hx
  have hc := chernAt_type (Atlas.open_pure h O) m x
  have hw : ofType 1 1 (ddcu n (weightOver O hd m) x) := ofType_iff.mpr (complexLevi_mem _ _)
  have hh := ofType_iff.mpr (Submodule.sub_mem _ (ofType_iff.mp hc) (ofType_iff.mp hw))
  apply sub_eq_zero.mp
  apply (realize11_zero_iff hh).mp
  apply put_injective
  rw [← realize_type11 hh,map_sub,realize_type11 hc,curvature_over h O hd m hx,ddcu,
    realize_ddc hs.two,map_zero]
  exact sub_self _

end WeilFrames
end DivisorNeighborhoods.Lecture
