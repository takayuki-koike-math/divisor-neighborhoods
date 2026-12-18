module

public import Bridges.PrimitiveV7All
public import Bridges.EdgeRestrictChern

/-!
# Restricting tangent-space forms along the ANNS open inclusion

Use the actual derivative of the embedding. The two coordinate systems
coincide as germs. No ambient smoothness is assumed of an arbitrary local
metric on the pullback line.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Native
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS ManifoldExteriorDerivative Bundle Kahler Primitive Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000
attribute [local instance] Primitive.realStructure

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} {n : ℕ}
    (h : A.Pure n) (O : Opens X) {p : ℕ}

def restrictForm (α : letI := h.charted; Section (E := H n) (M := X) p) :
    letI := (Atlas.open_pure h O).charted
    Section (E := H n) (M := O) p :=
  letI := h.charted
  letI := (Atlas.open_pure h O).charted
  fun x => (α x.val).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) (Subtype.val : O → X) x)

theorem inverse_germ (x : O) :
    let c := h.coord x.val
    let d := (Atlas.open_pure h O).coord x
    (Subtype.val : O → X) ∘ d.symm =ᶠ[𝓝 (d x)] c.symm := by
  intro c d
  have hd := d.map_source ((Atlas.open_pure h O).mem x)
  have hi : (d.symm (d x)).val ∈ c.source := by
    rw [d.left_inv ((Atlas.open_pure h O).mem x)]
    exact h.mem x.val
  have hs := continuous_subtypeVal.continuousAt.comp (d.symm.continuousAt hd)
  filter_upwards [d.open_target.eventually_mem hd,
    hs.eventually (c.open_source.eventually_mem hi)] with z hz hz'
  have he : c (d.symm z).val = z := (open_coord h x (d.symm z)).symm.trans (d.right_inv hz)
  exact (c.left_inv hz').symm.trans (congrArg c.symm he)

theorem restrict_coordinate (α : letI := h.charted; Section (E := H n) (M := X) p) (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    let c := h.coord x.val
    let d := (Atlas.open_pure h O).coord x
    coordinate d (restrictForm h O α) =ᶠ[𝓝 (d x)] coordinate c α := by
  let := h.charted
  let := h.complex ∞
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  intro c d
  let j := (Subtype.val : O → X)
  let f := j ∘ d.symm
  have hd : d x ∈ d.target := d.map_source (g.mem x)
  have hx : f (d x) ∈ c.source := by
    rw [show f (d x) = x.val from congrArg j (d.left_inv (g.mem x))]
    exact h.mem x.val
  have hs := continuous_subtypeVal.continuousAt.comp (d.symm.continuousAt hd)
  have hi : c ∘ f =ᶠ[𝓝 (d x)] id := by
    filter_upwards [d.open_target.eventually_mem hd] with z hz
    exact (open_coord h x (d.symm z)).symm.trans (d.right_inv hz)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,H n)) (n := ∞) x.val
  have hd' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,H n)) (n := ∞) x
  filter_upwards [d.open_target.eventually_mem hd,hs.eventually (c.open_source.eventually_mem hx),
    eventually_eventually_nhds.mpr hi] with z hz hcz he
  have he' : c ∘ f =ᶠ[𝓝 z] id := he
  have h₁ := (ChartTangentMaps.chart_mdifferentiable d hd').mdifferentiableAt_symm hz
  have h₂ := ((WeilFrames.inclusion_smooth h O).2 (d.symm z)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z h₂ h₁
  have eh : coordinate d (restrictForm h O α) z =
      ManifoldExteriorDerivative.pullback f α z := by
    change (α (f z)).compContinuousLinearMap
      ((mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) j (d.symm z)).comp
        (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) d.symm z)) = _
    rw [← hchain]
    rfl
  rw [eh,pullback_chart c hc f α hcz (h₂.comp z h₁)]
  unfold FormPullback.pullback
  rw [he'.self_of_nhds,he'.fderiv_eq,fderiv_id]
  rfl

end DivisorNeighborhoods.Lecture.Native
