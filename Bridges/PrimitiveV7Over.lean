module

public import Bridges.PrimitiveV7Natural

/-!
# The primitive and the Chern form on the pulled-back line

The metric here lives on the open manifold. The primitive is a smooth
compactly supported form on the same open manifold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.WeilFrames
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS ManifoldExteriorDerivative Bundle Kahler Primitive Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 260000
attribute [local instance] Primitive.realStructure

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} {n : ℕ}
    (h : A.Pure n) (O : Opens X) {p : ℕ}

open Exterior Bidegree
variable [T2Space X] [SecondCountableTopology X]
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

def chernSectionOver (m : (lineOver A D O).data.Metric) :
    letI := (Atlas.open_pure h O).charted
    Section (E := H n) (M := O) 2 :=
  let g := Atlas.open_pure h O
  letI := g.charted
  fun x => (realize11 (chernAt g m x)).compContinuousLinearMap (chartDifferential (H n) x)

def HasPrimitiveOver (m : (lineOver A D O).data.Metric) (q : ℕ) : Prop :=
  let g := Atlas.open_pure h O
  letI := g.charted
  letI := g.complex ∞
  let F := choose A hd
  WithOrder (Shrink.inside O (supportOf A D)) univ (F.localBase h O)
    (F.localEquations h O).w q (chernSectionOver h O m)

theorem restrict_chernSection (F : WeilFrames A D) (m : (line A D).data.Metric) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    chernSectionOver h O (F.restrictMetric h O m) = Native.restrictForm h O (chernSection h m) := by
  let := h.charted
  let := h.complex ∞
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  funext x
  let c := chartAt (H n) x.val
  let d := chartAt (H n) x
  let j := (Subtype.val : O → X)
  have he : c ∘ j = d := funext fun y => (open_coord h x y).symm
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,H n)) (n := ∞) x.val
  have hj := ((inclusion_smooth h O).2 x).mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt 𝓘(ℝ,H n) 𝓘(ℝ,H n) c (j x) :=
    (ChartTangentMaps.chart_mdifferentiable c hc).mdifferentiableAt (h.mem _)
  have hh : chartDifferential (H n) x = (chartDifferential (H n) x.val).comp
      (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) j x) := by
    change mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) d x = _
    rw [← he]
    exact mfderiv_comp x h₁ hj
  change (realize11 (chernAt (Atlas.open_pure h O) (F.restrictMetric h O m) x)).compContinuousLinearMap
    (chartDifferential (H n) x) = _
  rw [F.restrict_chern h O m x,hh]
  rfl

theorem restrict_primitive (m : (line A D).data.Metric) {q : ℕ}
    (he : HasPrimitive h hd m (O : Set X) q) :
    HasPrimitiveOver h O hd ((choose A hd).restrictMetric h O m) q := by
  let := h.charted
  let := h.complex ∞
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  let F := choose A hd
  obtain ⟨η,ξ,hη,hξ,hbar,⟨K,hK,hsub,hout⟩,hv,ht⟩ := he
  unfold HasPrimitiveOver
  dsimp only
  rw [F.restrict_chernSection h O m]
  refine ⟨Native.restrictForm h O η,Native.restrictForm h O ξ,Native.restrict_smooth h O η hη,
    Native.restrict_smooth h O ξ hξ,?_,⟨Shrink.inside O K,Shrink.compact hsub hK,subset_univ _,?_⟩,
    ?_,?_⟩
  · intro x v
    exact hbar x.val ((mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) (Subtype.val : O → X) x) ∘ v)
  · intro x hx
    rw [Native.restrictForm,hout x.val hx]
    rfl
  · intro y hy i hi
    exact Native.restrict_divisible h O η y (hv y.val hy i hi.1)
  · have eq : Native.restrictForm h O η + Native.restrictForm h O ξ =
        Native.restrictForm h O (η + ξ) := by rfl
    rw [eq]
    exact Native.restrict_exact h O (chernSection h m) (η + ξ) (hη.add hξ) ht

end DivisorNeighborhoods.Lecture.WeilFrames
