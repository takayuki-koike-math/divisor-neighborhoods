module

public import Bridges.TraceTestMetricV7
public import Bridges.PrimitiveV7Regular
public import Bridges.SectionForm
public import Bridges.Equation43

/-!
# Restricting the Kähler form of Theorem 1.1

Use the restrictions of the centered complex charts as the charts of
the ANNS atlas. The section on the open set is built from the original
pointwise coefficients. Transport in the ambient atlas identifies its
whole local expression, including the germ needed for closedness.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.OnOpen
open Set Filter Kahler Exterior
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

open ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ManifoldExteriorDerivative
variable (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] (Ω : TopologicalSpace.Opens X)

def complexAtlas : Atlas Ω where
  chart x := ⟨n,chartAt (H n) x⟩
  mem x := mem_chart_source (H n) x
  transition _ _ _ hx hy := ⟨continuousAt_id,Gluing.analytic_change hx hy⟩

theorem pure : (complexAtlas n Ω).Pure n := fun _ => rfl

variable {n}
local instance complexCharts : ChartedSpace (H n) Ω := (pure n Ω).charted
local instance complexStructure : IsManifold 𝓘(ℂ,H n) ∞ Ω := (pure n Ω).complex ∞

local instance realStructure : IsManifold 𝓘(ℝ,H n) ∞ Ω := Gluing.real_manifold (H n) Ω

theorem forward (x y : Ω) :
    chartAt (H n) x y = chartAt (H n) x.val y.val := rfl

theorem inverse (x : Ω) {z : H n} (hz : z ∈ (chartAt (H n) x).target) :
    ((chartAt (H n) x).symm z).val = (chartAt (H n) x.val).symm z :=
  (chartAt (H n) x.val).subtypeRestr_symm_apply ⟨x⟩ hz

theorem change_eq (x y : Ω) : change (H n) x y = change (H n) x.val y.val := by
  apply Filter.EventuallyEq.fderiv_eq
  let c := chartAt (H n) x
  filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ x))] with z hz
  exact congrArg (chartAt (H n) y.val) (inverse Ω x hz)

variable (k : Kahler.Background (H n) X)

def sectionForm : Section (E := H n) (M := Ω) 2 :=
  fun x => (k.coeff x.val x.val).compContinuousLinearMap (chartDifferential (H n) x)

theorem coordinate_eq (y : Ω) {z : H n} (hz : z ∈ (chartAt (H n) y).target) :
    coordinate (chartAt (H n) y) (sectionForm Ω k) z =
      k.coeff y.val ((chartAt (H n) y.val).symm z) := by
  let c := chartAt (H n) y
  let x := c.symm z
  let d := chartAt (H n) x
  let t := d ∘ c.symm
  have hx : x ∈ d.source := mem_chart_source _ _
  have hy : x ∈ c.source := c.map_target hz
  have he : c x = z := c.right_inv hz
  have ht : AnalyticAt ℂ t z := he ▸ Gluing.analytic_change hy hx
  have ht' : AnalyticAt ℂ (c ∘ d.symm) (t z) := Gluing.analytic_change hx hy
  have hd : fderiv ℝ t z = (chartDifferential (H n) x).comp
      (ANNS.ChartTangentMaps.inverseTangent c z) :=
    chart_comp_fderiv d (IsManifold.chart_mem_maximalAtlas x) c.symm hx
      ((ANNS.ChartTangentMaps.chart_mdifferentiable c
        (IsManifold.chart_mem_maximalAtlas y)).mdifferentiableAt_symm hz)
  have hi : (c ∘ d.symm) ∘ t =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.eventually_mem hz,
      (c.continuousAt_symm hz).eventually (d.open_source.eventually_mem hx)] with u hu hu'
    exact (congrArg c (d.left_inv hu')).trans (c.right_inv hu)
  have hh := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ht'.restrictScalars.differentiableAt ht.restrictScalars.differentiableAt,
    hd,fderiv_id] at hh
  have hxy : x.val ∈ (chartAt (H n) y.val).source := hy.2
  change (k.coeff x.val x.val).compContinuousLinearMap
    ((chartDifferential (H n) x).comp (ANNS.ChartTangentMaps.inverseTangent c z)) = _
  rw [k.transport x.val y.val hxy,← change_eq Ω x y,← inverse Ω y hz]
  ext v
  exact congrArg (k.coeff y.val x.val) (funext fun i => congrArg (fun L => L (v i)) hh)

theorem coordinate_germ (y : Ω) :
    coordinate (chartAt (H n) y) (sectionForm Ω k) =ᶠ[𝓝 (chartAt (H n) y y)]
      k.coeff y.val ∘ (chartAt (H n) y.val).symm :=
  ((chartAt (H n) y).open_target.eventually_mem
    ((chartAt (H n) y).map_source (mem_chart_source _ y))).mono
    (fun _ hz => coordinate_eq Ω k y hz)

theorem at_center (y : Ω) :
    coordinate (chartAt (H n) y) (sectionForm Ω k) (chartAt (H n) y y) =
      k.coeff y.val y.val := by
  rw [(coordinate_germ Ω k y).self_of_nhds,Function.comp_apply,forward Ω,
    (chartAt (H n) y.val).left_inv (mem_chart_source _ y.val)]

variable {k}

/-- The ANNS smoothness, positivity and closedness tests for the restricted form. -/
theorem isKahlerSection (hk : k.IsKahler) : IsKahlerSection (sectionForm Ω k) := by
  refine ⟨?_,?_,?_⟩
  · have hs (x : Ω) : Primitive.Regular (sectionForm Ω k) x :=
      ⟨x,mem_chart_source _ x,(hk.smooth x.val).congr_of_eventuallyEq (coordinate_germ Ω k x)⟩
    exact fun y z hz => (Primitive.Regular.chart y hz (hs _)).contDiffWithinAt
  · intro y
    rw [at_center Ω]
    exact k.pos _
  · intro y
    exact (coordinate_germ Ω k y).extDeriv_eq.trans (hk.closed y.val)

theorem inclusion_germ (y : Ω) :
    Tensor.inclusionChart y =ᶠ[𝓝 (chartAt (H n) y y)] id := by
  let c := chartAt (H n) y
  filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ y))] with z hz
  exact c.right_inv hz

/-- No independent metric on Ω is required. The equality of coefficients
is also used to identify the top exterior power in real coordinates. -/
theorem restrict_form [SigmaCompactSpace X] (hk : k.IsKahler) :
    ∃ κ : Kahler.Form (H n) Ω, Tensor.Restriction k κ ∧
      ∀ y : Ω, κ.toBackground.coeff y y = k.coeff y.val y.val := by
  have : SigmaCompactSpace Ω := VersionSeven.domain_sigma (H n) Ω.isOpen
  obtain ⟨κ,hκ⟩ := (isKahlerSection Ω hk).realize
  have he (y : Ω) : κ.toBackground.coeff y y = k.coeff y.val y.val := by
    change coordinate (chartAt (H n) y) κ.sectionForm (chartAt (H n) y y) = _
    rw [hκ,at_center Ω]
  refine ⟨κ,⟨fun y => analyticAt_id.congr (inclusion_germ Ω y).symm,?_⟩,he⟩
  intro y
  rw [he y,(inclusion_germ Ω y).fderiv_eq,fderiv_id]
  rfl

end DivisorNeighborhoods.Trace.OnOpen
