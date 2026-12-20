module

public import Bridges.Normalized.SuspensionType

/-!
# The signed radius in the normal circle bundle of Lemma 3.1

Use the unitary frame over a base point and the ordinary circle chart.
In these coordinates a ray has the smooth expression (b, t • ζ), also
when the signed radius vanishes.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open Bundle Set Filter
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

local notation "F" => EuclideanSpace ℝ (Fin 1)
local notation "B" => (Fin 3 → ℝ)

variable {X : Type} [TopologicalSpace X] {Y : Set X}
    {E : Y → Type} [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    (e : NormalFrames E)

theorem unit_frame (u : UnitNormals E) :
    ∃ c : OpenPartialHomeomorph (UnitNormals E) (Y × Circle), u ∈ c.source ∧
      ∀ᶠ v in 𝓝 u, ∀ t : ℝ, e.chart (foot u) (ray t v) = ((c v).1, t • ((c v).2 : ℂ)) := by
  let b := foot u
  let s := (e.chart b).baseSet
  let W := foot (E := E) ⁻¹' s
  have hu : u ∈ W := e.at_base b
  have ho : IsOpen W := (e.chart b).open_baseSet.preimage e.continuous_foot
  let d : W ≃ₜ s × Circle := e.unitChart b subset_rfl
  let f : W → Y × Circle := fun v => ((d v).1.val, (d v).2)
  have hf : Topology.IsOpenEmbedding f :=
    ((e.chart b).open_baseSet.isOpenEmbedding_subtypeVal.prodMap
      Topology.IsOpenEmbedding.id).comp d.isOpenEmbedding
  let : Nonempty W := ⟨⟨u,hu⟩⟩
  let : Nonempty Y := ⟨b⟩
  let c := hf.toOpenPartialHomeomorph.lift_openEmbedding ho.isOpenEmbedding_subtypeVal
  refine ⟨c,⟨⟨u,hu⟩,?_,rfl⟩,?_⟩
  · exact mem_univ _
  filter_upwards [ho.eventually_mem hu] with v hv
  have hcv : c v = f ⟨v,hv⟩ :=
    hf.toOpenPartialHomeomorph.lift_openEmbedding_apply ho.isOpenEmbedding_subtypeVal
      (x := ⟨v,hv⟩)
  intro t
  rw [hcv]
  have hmem : ray t v ∈ (e.chart b).source := (e.chart b).mem_source.mpr hv
  have hbase := congrArg Prod.fst ((e.chart b).mk_proj_snd hmem).symm
  have hscale := e.scale b v.val t ((e.chart b).mem_source.mpr hv)
  exact Prod.ext hbase hscale

variable [ChartedSpace ℂ Y]

def unitModel : (ℂ × F) ≃L[ℝ] B :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

def unitCoord (u : UnitNormals E) : OpenPartialHomeomorph (UnitNormals E) B :=
  let c := (unit_frame e u).choose
  (c.trans (chartAt (ModelProd ℂ F) (c u))).transHomeomorph unitModel.toHomeomorph

/-- Product charts of the unit normal circle bundle in the given frames. -/
@[instance_reducible] def unitAtlas : ChartedSpace B (UnitNormals E) where
  atlas := range (unitCoord e)
  chartAt := unitCoord e
  mem_chart_source u := ⟨(unit_frame e u).choose_spec.1,
    mem_chart_source (ModelProd ℂ F) ((unit_frame e u).choose u)⟩
  chart_mem_atlas u := mem_range_self u

/-- Smoothness jointly in the signed radial variable and the unit normal. -/
theorem smooth_ray (t : ℝ) (u : UnitNormals E) :
    letI := unitAtlas e
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,B)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun p : ℝ × UnitNormals E => e.chart (foot u) (ray p.1 p.2)) (t,u) := by
  let := unitAtlas e
  let c := (unit_frame e u).choose
  let d := unitCoord e u
  have hc : ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,ℂ).prod (𝓡 1)) ∞ c u := by
    apply contMDiffAt_iff.mpr
    refine ⟨c.continuousAt (unit_frame e u).choose_spec.1,?_⟩
    apply ContDiffAt.contDiffWithinAt
    apply unitModel.symm.contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [d.open_target.mem_nhds (d.map_source (mem_chart_source B u))] with z hz
    exact unitModel.injective ((d.right_inv hz).trans (unitModel.apply_symm_apply z).symm)
  have hζ : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    exact contMDiff_coe_sphere
  have hp : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,B)) (𝓘(ℝ,ℂ).prod (𝓡 1)) ∞
      (fun p : ℝ × UnitNormals E => c p.2) (t,u) :=
    hc.comp (t,u) contMDiffAt_snd
  have ht : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ) ∞
      (Prod.fst : ℝ × UnitNormals E → ℝ) (t,u) := contMDiffAt_fst
  apply (hp.fst.prodMk (ht.smul ((hζ _).comp (t,u) hp.snd))).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (unit_frame e u).choose_spec.2] with p h
  exact h p.1

end DivisorNeighborhoods.Gamma.Tube
