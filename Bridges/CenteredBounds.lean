module

public import Bridges.Lemma42

/-!
# Intrinsic meaning of the two differential bounds in (4.5)

At a point off the support, the estimates on the differential and the
two-form may be tested on the unit ball in the centered chart. The
constants are unchanged. There is no smooth choice of unitary frames
or chart centers in this formulation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Filter Set Gluing
open Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

variable {E M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {f : M → ℝ} {x y : M}

/-- The real linear change between the chosen source and target charts
is onto. A direct inverse also works without a choice of basis. -/
theorem change_surjective (hy : x ∈ (chartAt E y).source) :
    Function.Surjective (change E x y) := by
  let c := chartAt E x
  let d := chartAt E y
  let t := d ∘ c.symm
  let s := c ∘ d.symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have he : s (d x) = c x := congrArg c (d.left_inv hy)
  have hu := (d.continuousAt_symm (d.map_source hy)).tendsto
  rw [d.left_inv hy] at hu
  have hi : t ∘ s =ᶠ[𝓝 (d x)] id := by
    filter_upwards [d.open_target.eventually_mem (d.map_source hy),
      hu.eventually (c.open_source.eventually_mem hx)] with z hz hz'
    simp only [t,s,Function.comp_apply,c.left_inv hz',d.right_inv hz,id_eq]
  have hs : AnalyticAt ℂ s (d x) := analytic_change hy hx
  have ht : AnalyticAt ℂ t (s (d x)) := he.symm ▸ analytic_change hx hy
  have hh := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (d x) ht.restrictScalars.differentiableAt hs.restrictScalars.differentiableAt,
    he,fderiv_id] at hh
  intro v
  exact ⟨fderiv ℝ s (d x) v,congrArg (fun L => L v) hh⟩

theorem SmoothAt.levi_change (hf : SmoothAt E f x) (hy : x ∈ (chartAt E y).source) :
    levi E f x = (Connection.ddc (localFn E f y) (chartAt E y x)).compContinuousLinearMap
      (change E x y) := by
  let c := chartAt E x
  let d := chartAt E y
  let t := d ∘ c.symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have he : t (c x) = d x := congrArg d (c.left_inv hx)
  have ht : AnalyticAt ℂ t (c x) := analytic_change hx hy
  have hs : ContDiffAt ℝ 2 (localFn E f y) (t (c x)) :=
    he.symm ▸ (hf.overlap hy).of_le (by simp)
  have hc := (c.continuousAt_symm (c.map_source hx)).tendsto
  rw [c.left_inv hx] at hc
  have hj : localFn E f x =ᶠ[𝓝 (c x)] localFn E f y ∘ t := by
    filter_upwards [hc.eventually (d.open_source.eventually_mem hy)] with z hz
    change f (c.symm z) = f (d.symm (d (c.symm z)))
    rw [d.left_inv hz]
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  rw [levi,Connection.ddc_congr hj,Connection.ddc_pullback ht hs,he]
  rfl

def operatorBounds (k : Background E M) (f : M → ℝ) (y x : M) (C D : ℝ) : Prop :=
  (∀ v : E, (k.length y).size x v ≤ 1 →
    ‖fderiv ℝ (localFn E f y) (chartAt E y x) v‖ ^ 2 ≤ C) ∧
  (∀ v : Fin 2 → E, (∀ i, (k.length y).size x (v i) ≤ 1) →
    ‖Connection.ddc (localFn E f y) (chartAt E y x) v‖ ≤ D)

theorem size_change (k : Background E M) (hy : x ∈ (chartAt E y).source) (v : E) :
    (k.length x).size x v = (k.length y).size x (change E x y v) :=
  congrArg Real.sqrt (Background.line_transport hy _ _ (k.transport x y hy) v)

theorem operatorBounds_iff (k : Background E M) (hf : SmoothAt E f x)
    (hy : x ∈ (chartAt E y).source) (C D : ℝ) :
    operatorBounds k f x x C D ↔ operatorBounds k f y x C D := by
  have hd := hf.diff_change hy
  have ht := hf.levi_change hy
  unfold diff at hd
  unfold levi at ht
  constructor
  · rintro ⟨hg,hθ⟩
    constructor
    · intro v hv
      obtain ⟨w,rfl⟩ := change_surjective hy v
      rw [hd] at hg
      exact hg w ((size_change k hy w).symm ▸ hv)
    · intro v hv
      choose w hw using fun j => change_surjective hy (v j)
      have hw' : change E x y ∘ w = v := funext hw
      rw [ht] at hθ
      have he := hθ w (fun i => by rw [size_change k hy,hw i]; exact hv i)
      rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply,hw'] at he
  · rintro ⟨hg,hθ⟩
    constructor
    · intro v hv
      rw [hd,ContinuousLinearMap.comp_apply]
      exact hg _ ((size_change k hy v) ▸ hv)
    · intro v hv
      rw [ht,ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact hθ _ fun i => (size_change k hy (v i)) ▸ hv i

/-- Only the last two inequalities of (4.5). The radius comparison is
automatic for smooth Hermitian metrics near a compact support. -/
def derivativeBounds (k : Background E M) (Y : Set M) (ψ r : M → ℝ) (μ : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y,
    operatorBounds k ψ x x (B * (r x ^ 2)⁻¹) (B * r x ^ (2 * μ))

variable [TopologicalSpace X] {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] {σ : ∀ y, V y} {p : X → M}
    {g h : ContinuousMetric F V} {K : Set M} {μ : ℕ}

theorem centered_iff (k : Background E M) (r : Region σ p K)
    (hf : Regular E p (potential g σ)) :
    SmallMetric k g h σ p μ ↔
      derivativeBounds k {y | σ y = 0} (potential g σ) (Metric.radius h σ id) μ := by
  unfold derivativeBounds
  rw [← r.map_nearZeros]
  simp only [eventually_map]
  constructor
  · rintro ⟨B,hB,hb⟩
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with x hx
    obtain ⟨y,hy,hg,ht⟩ := hx
    exact (operatorBounds_iff k (hf x) hy _ _).mpr ⟨hg,ht⟩
  · rintro ⟨B,hB,hb⟩
    have he : ∀ᶠ x in Metric.nearZeros σ p,
        ∃ y : {y | σ y = 0}, p x ∈ (chartAt E y.val).source := by
      refine Filter.mem_comap.mpr ⟨⋃ y : {y | σ y = 0}, (chartAt E y.val).source,
        mem_nhdsSet_iff_forall.mpr ?_,?_⟩
      · intro x hx
        exact mem_of_superset ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
          (subset_iUnion (fun y : {y | σ y = 0} => (chartAt E y.val).source) ⟨x,hx⟩)
      · exact fun _ hx => mem_iUnion.mp hx
    refine ⟨B,hB,?_⟩
    filter_upwards [he,hb] with x ⟨y,hy⟩ hx
    exact ⟨y,hy,(operatorBounds_iff k (hf x) hy _ _).mp hx⟩

end DivisorNeighborhoods.Kahler
