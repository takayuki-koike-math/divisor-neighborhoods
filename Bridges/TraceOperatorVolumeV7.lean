module

public import Bridges.TraceOpenVolumeV7
public import Bridges.TraceVolumeV7

/-!
# Change of variables for the real charts of Lemma 2.1

Keep the original coordinate functions on X and restrict their sources to
Ω. The inverse is extended by a constant off the target for measurability.
Uniqueness from compact tests is applied on Ω, where the volume is finite.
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

open MeasureTheory ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped NNReal ENNReal Classical
local notation "Box" => ANNS.BoxFormStokes.Model
variable {r n : ℕ} {X : Type} [TopologicalSpace X] {I : Type}
    {c : I → OpenPartialHomeomorph X (Box r)} {Ω : TopologicalSpace.Opens X}

variable (x : Ω) (i : I)

def back (x : Ω) (e : OpenPartialHomeomorph X (Box r)) : Box r → Ω :=
  let d := e.subtypeRestr ⟨x⟩
  d.target.piecewise d.symm (fun _ => x)

theorem back_eq (e : OpenPartialHomeomorph X (Box r)) {z : Box r}
    (hz : z ∈ (e.subtypeRestr ⟨x⟩).target) :
    back x e z = (e.subtypeRestr ⟨x⟩).symm z := ite_eq_left hz

theorem back_val (e : OpenPartialHomeomorph X (Box r)) {z : Box r}
    (hz : z ∈ (e.subtypeRestr ⟨x⟩).target) : (back x e z).val = e.symm z := by
  rw [back_eq x e hz]
  exact e.subtypeRestr_symm_apply ⟨x⟩ hz

def opChart (x : Ω) (e : OpenPartialHomeomorph X (Box r)) :
    OpenPartialHomeomorph X (Box r) where
  toFun := e
  invFun := Subtype.val ∘ back x e
  source := e.source ∩ (Ω : Set X)
  target := (e.subtypeRestr ⟨x⟩).target
  map_source' y hy := e.map_subtype_source ⟨x⟩ (x := (⟨y,hy.2⟩ : Ω)) hy.1
  map_target' z hz :=
    ⟨by rw [Function.comp_apply,back_val x e hz]; exact e.map_target hz.1,(back x e z).property⟩
  left_inv' y hy := (back_val x e (e.map_subtype_source ⟨x⟩ (x := (⟨y,hy.2⟩ : Ω)) hy.1)).trans
    (e.left_inv hy.1)
  right_inv' z hz := (congrArg e (back_val x e hz)).trans (e.right_inv hz.1)
  open_source := e.open_source.inter Ω.isOpen
  open_target := (e.subtypeRestr ⟨x⟩).open_target
  continuousOn_toFun := e.continuousOn.mono inter_subset_left
  continuousOn_invFun := (e.continuousOn_symm.mono (e.subtypeRestr_target_subset ⟨x⟩)).congr
    (fun _ hz => back_val x e hz)

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_back (e : OpenPartialHomeomorph X (Box r)) : Measurable (back x e) :=
  (e.subtypeRestr ⟨x⟩).continuousOn_symm.measurable_piecewise continuousOn_const
    (e.subtypeRestr ⟨x⟩).open_target.measurableSet

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {v : I → Box r → ℂ}

/-- The density in the real Kähler chart gives exactly the measure law
used by the scalar divergence operator, on the entire restricted source. -/
theorem operator_volume [IsFiniteMeasure (μ.comap (Subtype.val : Ω → X))]
    (hv : VolumeCharts c volume μ v) (ρ : Box r → ℝ≥0)
    (hs : ContinuousOn (fun z => (ρ z : ℝ)) (opChart x (c i)).target)
    (he : ∀ z ∈ (opChart x (c i)).target, ((ρ z : ℝ) : ℂ) = v i z) :
    μ.restrict (opChart x (c i)).source = Measure.map (opChart x (c i)).symm
      ((volume.restrict (opChart x (c i)).target).withDensity (fun z => (ρ z : ℝ≥0∞))) := by
  let d := realCharts (show Nonempty Ω from ⟨x⟩) c i
  let b := back x (c i)
  let ν := μ.comap (Subtype.val : Ω → X)
  let w := fun z => (ρ z : ℝ≥0∞)
  let σ := (volume.restrict d.target).withDensity w
  have : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : ν.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap μ Ω.isOpen.isOpenEmbedding_subtypeVal
  have hb : Measurable b := measurable_back x _
  have ht := d.open_target.measurableSet
  have hw : AEMeasurable w (volume.restrict d.target) := by
    have hm : AEMeasurable (fun z => ENNReal.ofReal (ρ z : ℝ)) (volume.restrict d.target) :=
      (hs.aemeasurable ht).ennreal_ofReal
    simpa only [ENNReal.ofReal_coe_nnreal] using hm
  have hm : (σ.map b).restrict d.source = σ.map b := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hb.aemeasurable d.open_source.measurableSet).mpr
    filter_upwards [(withDensity_absolutelyContinuous (volume.restrict d.target) w).ae_le
      (ae_restrict_mem ht)] with z hz
    change back x (c i) z ∈ d.source
    rw [back_eq x (c i) hz]
    exact d.map_target hz
  have hu : ν.restrict d.source = σ.map b := by
    rw [← hm]
    apply restrict_of_complex_tests d.open_source
    intro u hc hk hu
    rw [restrict_tests (show Nonempty Ω from ⟨x⟩) hv i u hc hk hu,
      integral_map hb.aemeasurable hc.aestronglyMeasurable]
    unfold σ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw
      (Eventually.of_forall fun z => ENNReal.coe_lt_top)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem ht] with z hz
    change u (d.symm z) * v i z = (ρ z : ℝ≥0∞).toReal • u (back x (c i) z)
    rw [back_eq x (c i) hz,ENNReal.coe_toReal,Complex.real_smul,he z hz,mul_comm]
    rfl
  have h := congrArg (Measure.map (Subtype.val : Ω → X)) hu
  unfold ν at h
  erw [show d.source = (Subtype.val : Ω → X) ⁻¹' (c i).source from
      (c i).subtypeRestr_source ⟨x⟩,
    ← Measure.restrict_map measurable_subtypeVal (c i).open_source.measurableSet,
    map_comap_subtypeVal Ω.isOpen.measurableSet μ,Measure.restrict_restrict' Ω.isOpen.measurableSet,
    Measure.map_map measurable_subtypeVal hb] at h
  exact h

end DivisorNeighborhoods.Trace.OnOpen
