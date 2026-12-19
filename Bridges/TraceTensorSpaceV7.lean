module

public import Bridges.TraceTensorV7
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Zero extensions and L² of real (1,1)-forms in v7, §2
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

section Atlas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (H n) Y]
    [IsManifold 𝓘(ℂ,H n) ∞ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (κ : Kahler.Form (H n) Y)

/-- A single countable choice of charts for all the tensors. -/
structure Reader where
  center : Y → Y
  inside : ∀ x, x ∈ (chartAt (H n) (center x)).source
  measurable : ∀ a, Measurable (fun x => readAt κ (center x) x a)

/-- Compact tests can be taken inside single charts. The union of the
open pieces misses only a null set for the given volume. -/
def Reader.regular {κ : Kahler.Form (H n) Y} (R : Reader κ) (ν : Measure Y) : Prop :=
  ∃ W : ℕ → Set Y, (∀ i, IsOpen (W i)) ∧
    (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, R.center x = R.center y) ∧
    ∀ᵐ x ∂ν, ∃ i, x ∈ W i

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
private theorem inside_disjointed {U : ℕ → Set Y} (ho : ∀ j, IsOpen (U j))
    {x : Y} (hx : ∀ i, x ∉ frontier (U i)) {j : ℕ} (hj : x ∈ disjointed U j) :
    x ∈ interior (disjointed U j) := by
  rw [disjointed_eq_inf_compl] at hj ⊢
  have hnot (i) (hi : i < j) : x ∉ closure (U i) := by
    intro h
    exact hx i ⟨h,fun hu => (mem_iInter₂.mp hj.2 i hi) (interior_subset hu)⟩
  have h : ∀ᶠ z in 𝓝 x, ∀ i ∈ Finset.range j, z ∉ closure (U i) :=
    (Finset.eventually_all _).mpr fun i hi => isClosed_closure.isOpen_compl.eventually_mem
      (hnot i (Finset.mem_range.mp hi))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(ho j).eventually_mem hj.1,h] with z hz hz'
  exact ⟨hz,mem_iInter₂.mpr fun i hi hu => hz' i (Finset.mem_range.mpr hi) (subset_closure hu)⟩

theorem reader_exists [T2Space Y] [SecondCountableTopology Y] (ν : Measure Y) [SFinite ν] :
    ∃ R : Reader κ, R.regular ν := by
  classical
  cases isEmpty_or_nonempty Y with
  | inl h =>
    refine ⟨⟨id,fun x => isEmptyElim x,fun _ T _ => ?_⟩,fun _ => ∅,fun _ => isOpen_empty,
      fun _ x => isEmptyElim x,Eventually.of_forall fun x => isEmptyElim x⟩
    convert (MeasurableSet.empty (α := Y)) using 1
    ext x
    exact isEmptyElim x
  | inr h =>
    let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (H n) Y
    let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    have ball (x : Y) : ∃ W : Set Y, x ∈ W ∧ IsOpen W ∧ W ⊆ (chartAt (H n) x).source ∧
        ν (frontier W) = 0 := by
      obtain ⟨b,hb,hs⟩ := Metric.mem_nhds_iff.mp
        ((chartAt (H n) x).open_source.mem_nhds (mem_chart_source _ _))
      obtain ⟨r,hr,he⟩ := exists_null_frontier_thickening ν {x} hb
      rw [Metric.thickening_singleton] at he
      exact ⟨_,Metric.mem_ball_self hr.1,Metric.isOpen_ball,
        (Metric.ball_subset_ball hr.2.le).trans hs,he⟩
    choose W hw ho hsub hn using ball
    obtain ⟨S,hS,hcov⟩ := TopologicalSpace.countable_cover_nhds fun x => (ho x).mem_nhds (hw x)
    obtain ⟨x⟩ := h
    obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃ y ∈ S, W y)
    obtain ⟨e,rfl⟩ := hS.exists_eq_range ⟨z,hz⟩
    let U := fun j => W (e j)
    have he : ∀ y, ∃ j, y ∈ disjointed U j := by
      intro y
      apply mem_iUnion.mp
      rw [iUnion_disjointed]
      obtain ⟨a,⟨j,rfl⟩,hj⟩ := mem_iUnion₂.mp
        (hcov.symm ▸ mem_univ y : y ∈ ⋃ a ∈ range e, W a)
      exact mem_iUnion.mpr ⟨j,hj⟩
    choose J hJ using he
    have unique (i : ℕ) (x : Y) (hx : x ∈ disjointed U i) : J x = i := by
      by_contra hh
      exact Set.disjoint_left.mp (disjoint_disjointed U hh) (hJ x) hx
    refine ⟨⟨fun x => e (J x),fun x => hsub _ (disjointed_subset U _ (hJ x)),?_⟩,?_⟩
    case refine_2 =>
      refine ⟨fun i => interior (disjointed U i),fun _ => isOpen_interior,?_,?_⟩
      · intro i x hx y hy
        exact congrArg e ((unique i x (interior_subset hx)).trans (unique i y (interior_subset hy)).symm)
      · have hall : ∀ᵐ y ∂ν, ∀ i, y ∉ frontier (U i) :=
          ae_all_iff.mpr fun i => by simpa only [ae_iff,not_not,ofPred_mem_eq] using hn (e i)
        filter_upwards [hall] with y hy
        exact ⟨J y,inside_disjointed (fun i => ho (e i)) hy (hJ y)⟩
    intro a T hT
    have eq : (fun x => readAt κ (e (J x)) x a) ⁻¹' T =
        ⋃ j, disjointed U j ∩ (fun x => readAt κ (e j) x a) ⁻¹' T := by
      ext x
      refine ⟨fun h => mem_iUnion.mpr ⟨J x,hJ x,h⟩,fun h => ?_⟩
      obtain ⟨j,hj,ht⟩ := mem_iUnion.mp h
      have hje := unique j x hj
      simpa only [hje,mem_preimage] using ht
    rw [eq]
    apply MeasurableSet.iUnion
    intro j
    have hD := MeasurableSet.disjointed (f := U) (fun i => (ho (e i)).measurableSet) j
    have hc := (readAt_cont κ a (e j)).mono ((disjointed_subset U j).trans (hsub _))
    have hm := (MeasurableEmbedding.subtypeVal hD).measurableSet_image'
      ((continuousOn_iff_continuous_domRestrict.mp hc).measurable hT)
    convert hm using 1
    ext x
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨⟨x,hx⟩,ht,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩

variable {κ} (R : Reader κ)

def Reader.value (a : forms n Y) (x : Y) : Fiber n := readAt κ (R.center x) x a

omit [OpensMeasurableSpace Y] in
theorem Reader.norm_continuous (hn : 2 ≤ n) (a : forms n Y) :
    Continuous (fun x => ‖R.value a x‖) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx := mem_chart_source (H n) x
  apply ((readAt_cont κ a x).continuousAt ((chartAt (H n) x).open_source.mem_nhds hx)).norm.congr
  filter_upwards [(chartAt (H n) x).open_source.eventually_mem hx] with y hy
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    readAt_inner κ hn hy,Reader.value,readAt_inner κ hn (R.inside y)]

end Atlas

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}
    (R : Reader κ)

abbrev Field (μ : Measure X) (n : ℕ) := X →ₘ[μ] Fiber n
abbrev Space (μ : Measure X) (n : ℕ) := Lp (Fiber n) 2 μ

open Classical in
def Reader.extend (a : forms n Ω) (x : X) : Fiber n :=
  if h : x ∈ Ω then R.value a ⟨x,h⟩ else 0

theorem Reader.extend_measurable (a : forms n Ω) : Measurable (R.extend a) := by
  let p := Subtype.val (p := fun z : X => z ∈ Ω)
  have he : R.extend a = Function.extend p (R.value a) (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ Ω
    · exact (dite_eq_left hx).trans (Function.Injective.extend_apply
        (show Function.Injective p from Subtype.val_injective) (R.value a) (fun _ => 0) ⟨x,hx⟩).symm
    · rw [Reader.extend,dite_eq_right hx,Function.extend_apply' _ _ _ (by simpa [p])]
  exact he ▸ (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).measurable_extend
    (R.measurable a) measurable_const

def Reader.field : forms n Ω →ₗ[ℝ] Field μ n where
  toFun a := AEEqFun.mk (R.extend a) (R.extend_measurable a).aestronglyMeasurable
  map_add' a b := by
    rw [AEEqFun.mk_add_mk]
    apply AEEqFun.ext
    apply Filter.EventuallyEq.trans (AEEqFun.coeFn_mk _ _)
    refine Filter.EventuallyEq.trans ?_ (AEEqFun.coeFn_mk _ _).symm
    filter_upwards with x
    by_cases hΩ : x ∈ Ω <;> simp [Reader.extend,hΩ,Reader.value]
  map_smul' c a := by
    rw [RingHom.id_apply,AEEqFun.smul_mk]
    apply AEEqFun.ext
    apply Filter.EventuallyEq.trans (AEEqFun.coeFn_mk _ _)
    refine Filter.EventuallyEq.trans ?_ (AEEqFun.coeFn_mk _ _).symm
    filter_upwards with x
    by_cases hΩ : x ∈ Ω <;> simp [Reader.extend,hΩ,Reader.value]

theorem Reader.field_ae (a : forms n Ω) :
    ⇑(R.field μ a) =ᵐ[μ] R.extend a := AEEqFun.coeFn_mk _ _

theorem Reader.injective (hn : 2 ≤ n) [hpos : (μ.comap (Subtype.val : Ω → X)).IsOpenPosMeasure] :
    Function.Injective (R.field μ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have hzero := (R.field_ae μ a).symm
  rw [ha] at hzero
  have he := hzero.trans AEEqFun.coeFn_zero
  have hν : (fun x => ‖R.value a x‖) =ᵐ[μ.comap (Subtype.val : Ω → X)] fun _ => (0 : ℝ) := by
    rw [EventuallyEq,ae_iff]
    refine (comap_subtypeVal_apply Ω.isOpen.measurableSet μ _).trans ?_
    apply measure_mono_null _ (ae_iff.mp he)
    rintro _ ⟨x,hx,rfl⟩ hh
    exact hx (by simpa [Reader.extend,x.property] using congrArg norm hh)
  have hnz := ((R.norm_continuous hn a).ae_eq_iff_eq _ continuous_const).mp hν
  apply Subtype.ext
  funext x
  exact readAt_zero κ (R.inside x) a (norm_eq_zero.mp (congrFun hnz x))

/-- A form supported on a compact subset has square-integrable zero extension. -/
theorem Reader.lift [T2Space X] [IsFiniteMeasureOnCompacts μ] (hn : 2 ≤ n) (a : forms n Ω)
    {K : Set Ω} (hk : IsCompact K) (h0 : ∀ x ∉ K, a.val x = 0) :
    ∃ z : Space μ n, z.val = R.field μ a := by
  obtain ⟨B,hB⟩ := hk.bddAbove_image (R.norm_continuous hn a).continuousOn
  let s := Subtype.val '' K
  have hs : IsCompact s := hk.image continuous_subtypeVal
  have hm : MemLp (R.extend a) 2 μ := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.measure_lt_top⟩
    have hb : MemLp (R.extend a) 2 (μ.restrict s) := by
      apply MemLp.of_bound (R.extend_measurable a).aestronglyMeasurable B
      filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
      obtain ⟨z,hz,rfl⟩ := hx
      rw [Reader.extend,dite_eq_left z.property]
      exact hB (mem_image_of_mem _ hz)
    have e : s.indicator (R.extend a) = R.extend a := by
      funext x
      by_cases hx : x ∈ s
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx]
      symm
      by_cases h : x ∈ Ω
      · let y : Ω := ⟨x,h⟩
        have he := h0 y (fun hy => hx ⟨y,hy,rfl⟩)
        rw [Reader.extend,dite_eq_left h]
        change normalize (κ.toBackground.coeff (R.center y) y) (localize (R.center y) y (a.val y)) = 0
        rw [he,map_zero,map_zero]
      · rw [Reader.extend,dite_eq_right h]
    have h := (memLp_indicator_iff_restrict hs.measurableSet.nullMeasurableSet).mpr hb
    rwa [e] at h
  exact ⟨hm.toLp _, AEEqFun.ext (hm.coeFn_toLp.trans (R.field_ae μ a).symm)⟩

/-- Contraction is a fixed bounded linear map on the coefficient space. -/
def trace (n : ℕ) : Space μ n →ₗ[ℝ] Lp ℝ 2 μ :=
  (contract (n := n)).compLpₗ 2 μ

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem trace_cont : Continuous (trace μ n) :=
  ((contract (n := n)).compLpL 2 μ).continuous

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem trace_ae (a : Space μ n) :
    ⇑(trace μ n a) =ᵐ[μ] fun x => contract (a x) := contract.coeFn_compLp a

section Weights

variable [ChartedSpace (H n) X] {ι : Type*} [Fintype ι] {V : ι → Set X}
    (w : LocalWeights n Ω V) (j₀ j : ι)

omit [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]

theorem root_measurable : Measurable (w.root j₀ j) := by
  classical
  exact Measurable.ite Ω.isOpen.measurableSet ((w.smooth j).continuous.sqrt.measurable)
    measurable_const

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem root_bound (x : X) : ‖w.root j₀ j x‖ ≤ 1 := by
  classical
  by_cases hx : x ∈ Ω
  · rw [w.root_on j₀ j hx,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (w.le_one j x)
  · by_cases he : j = j₀ <;> simp [LocalWeights.root,hx,he]

theorem weight_mem (a : Space μ n) :
    MemLp (fun x => w.root j₀ j x • a x) 2 μ := by
  apply (Lp.memLp a).mono ((root_measurable w j₀ j).aestronglyMeasurable.smul
    (Lp.stronglyMeasurable a).aestronglyMeasurable)
  filter_upwards with x
  change ‖w.root j₀ j x • a x‖ ≤ _
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (root_bound w j₀ j x)

/-- The square root acts on the Hilbert space. -/
def weight : Space μ n →ₗ[ℝ] Space μ n where
  toFun a := (weight_mem μ w j₀ j a).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(weight_mem μ w j₀ j (a+b)).coeFn_toLp,Lp.coeFn_add a b,
      Lp.coeFn_add ((weight_mem μ w j₀ j a).toLp _) ((weight_mem μ w j₀ j b).toLp _),
      (weight_mem μ w j₀ j a).coeFn_toLp,(weight_mem μ w j₀ j b).coeFn_toLp] with x h e h' ha hb
    rw [h,e,h',Pi.add_apply,Pi.add_apply,ha,hb,smul_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(weight_mem μ w j₀ j (c • a)).coeFn_toLp,Lp.coeFn_smul c a,
      Lp.coeFn_smul c ((weight_mem μ w j₀ j a).toLp _),
      (weight_mem μ w j₀ j a).coeFn_toLp] with x h e h' ha
    rw [RingHom.id_apply,h,e,h',Pi.smul_apply,Pi.smul_apply,ha,smul_comm]

theorem weight_ae (a : Space μ n) :
    ⇑(weight μ w j₀ j a) =ᵐ[μ] fun x => w.root j₀ j x • a x :=
  (weight_mem μ w j₀ j a).coeFn_toLp

theorem weight_symm (a b : Space μ n) :
    ⟪weight μ w j₀ j a,b⟫_ℝ = ⟪a,weight μ w j₀ j b⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_ae μ w j₀ j a,weight_ae μ w j₀ j b] with x ha hb
  rw [ha,hb,real_inner_smul_left,real_inner_smul_right]

theorem trace_weight (a : Space μ n) :
    trace μ n (weight μ w j₀ j a) = w.weight μ j₀ j (trace μ n a) := by
  apply Lp.ext
  filter_upwards [trace_ae μ (weight μ w j₀ j a),w.weight_ae μ j₀ j (trace μ n a),
    weight_ae μ w j₀ j a,trace_ae μ a] with x h e ha ht
  rw [h,e,ha,ht,map_smul,smul_eq_mul]

def multiply (a : Field μ n) : Field μ n :=
  AEEqFun.mk (fun x => w.root j₀ j x ^ 2 • a x)
    (((root_measurable w j₀ j).pow_const 2).aestronglyMeasurable.smul a.aestronglyMeasurable)

private theorem multiply_ae (a : Field μ n) :
    ⇑(multiply μ w j₀ j a) =ᵐ[μ] fun x => w.root j₀ j x ^ 2 • a x := AEEqFun.coeFn_mk _ _

/-- On locally defined coefficients the multiplier is φ itself. -/
def localWeight : Field μ n →ₗ[ℝ] Field μ n where
  toFun := multiply μ w j₀ j
  map_add' a b := by
    apply AEEqFun.ext
    filter_upwards [multiply_ae μ w j₀ j (a+b),AEEqFun.coeFn_add a b,
      AEEqFun.coeFn_add (multiply μ w j₀ j a) (multiply μ w j₀ j b),
      multiply_ae μ w j₀ j a,multiply_ae μ w j₀ j b] with x h e h' ha hb
    rw [h,e,h',Pi.add_apply,Pi.add_apply,ha,hb,smul_add]
  map_smul' c a := by
    apply AEEqFun.ext
    filter_upwards [multiply_ae μ w j₀ j (c • a),AEEqFun.coeFn_smul c a,
      AEEqFun.coeFn_smul c (multiply μ w j₀ j a),multiply_ae μ w j₀ j a] with x h e h' ha
    rw [RingHom.id_apply,h,e,h',Pi.smul_apply,Pi.smul_apply,ha,smul_comm]

theorem localWeight_ae (a : Field μ n) :
    ⇑(localWeight μ w j₀ j a) =ᵐ[μ] fun x => w.root j₀ j x ^ 2 • a x :=
  multiply_ae μ w j₀ j a

def partition : HessianPartition (Field μ n) (weight μ w j₀) where
  into := { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  injective := Subtype.val_injective
  weight := localWeight μ w j₀
  partition a := by
    classical
    have e (x : X) : ∑ j, w.root j₀ j x ^ 2 = 1 := by
      by_cases hx : x ∈ Ω
      · simp_rw [fun i => w.root_on j₀ i hx,fun i => Real.sq_sqrt (w.nonneg i x)]
        exact (w.one x (subset_closure hx)).self_of_nhds
      · simp [LocalWeights.root,hx,ite_pow]
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_finsetSum Finset.univ (fun i => localWeight μ w j₀ i a),
      ae_all_iff.mpr (fun i => localWeight_ae μ w j₀ i a)] with x h hx
    rw [h,Finset.sum_apply]
    simp_rw [hx]
    rw [← Finset.sum_smul,e,one_smul]
  compatible i a := by
    apply AEEqFun.ext
    filter_upwards [weight_ae μ w j₀ i a,weight_ae μ w j₀ i (weight μ w j₀ i a),
      localWeight_ae μ w j₀ i a.val] with x ha he hx
    change weight μ w j₀ i (weight μ w j₀ i a) x = localWeight μ w j₀ i a.val x
    rw [he,ha,hx,smul_smul,sq]

end Weights

variable [ChartedSpace (H n) X] {ι : Type*} [Fintype ι] {V : ι → Set X}
    (w : LocalWeights n Ω V) (j₀ : ι)

theorem Reader.pairing (hn : 2 ≤ n) :
    GeometricPairing μ Ω (partition μ w j₀) κ.toBackground (forms n Ω) (R.field μ) (trace μ n) where
  scalar a z hz _ := by
    have he : ⇑z =ᵐ[μ] R.extend a :=
      (show z.val = R.field μ a from hz).symm ▸ R.field_ae μ a
    filter_upwards [he,trace_ae μ z] with x hx ht
    rw [ht,hx]
    by_cases h : x ∈ Ω
    · rw [Reader.extend,extendScalar,dite_eq_left h,dite_eq_left h]
      exact readAt_contract κ (by omega) (R.inside _) _
    · simp [Reader.extend,extendScalar,h]
  tensor a b v z hv hz _ _ := by
    have he : ⇑v =ᵐ[μ] R.extend a :=
      (show v.val = R.field μ a from hv).symm ▸ R.field_ae μ a
    have hf : ⇑z =ᵐ[μ] R.extend b :=
      (show z.val = R.field μ b from hz).symm ▸ R.field_ae μ b
    have eq : (fun x => ⟪v x,z x⟫_ℝ) =ᵐ[μ] extendScalar Ω (tensorPair κ.toBackground a.val b.val) := by
      filter_upwards [he,hf] with x hx hy
      rw [hx,hy]
      by_cases h : x ∈ Ω
      · rw [Reader.extend,Reader.extend,extendScalar,dite_eq_left h,dite_eq_left h,dite_eq_left h]
        exact readAt_inner κ hn (R.inside _) _ _
      · simp [Reader.extend,extendScalar,h]
    exact ⟨(L2.integrable_inner (𝕜 := ℝ) v z).congr eq,(L2.inner_def _ _).trans (integral_congr_ae eq)⟩

end DivisorNeighborhoods.Trace.Tensor
