module

public import Bridges.Gluing
public import Bridges.Coordinates
public import Bridges.Connection

/-!
# The metric estimates in manifold charts (v7, Lemma 4.1)

Use the actual metric on the bundle to define the logarithmic norm.
Its derivatives off the support are computed by differentiating the
local potential. Every chart used for this estimate is fixed before
choosing the level of the moving band.
-/

@[expose] public section
noncomputable section
open Set Filter Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff
namespace DivisorNeighborhoods.Gluing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W}
  {m q μ : ℕ} {D : Jet.DivisorData (E := E) Y m}
variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F]
  [FiberBundle F V]
  {h : ContinuousMetric F V} {σ : ∀ y, V y}

namespace Presentation
variable [FiniteDimensional ℂ E] (P : Presentation D L h σ)
    (A : Assembly.Adapted L D q) (R : Partition A)

/- Local representative of the canonical section in the adapted frame. -/
omit [NormedAddCommGroup F] [FiberBundle F V] [IsScalarTower ℝ ℂ E] in
theorem analytic_equation {y : M} {i : Y} (hi : y ∈ A.U i) :
    AnalyticAt ℂ (P.equation A i ∘ (chartAt E y).symm) (chartAt E y y) := by
  have hw := Coordinates.analytic_pull ((P.hol _).contMDiffAt
    ((L.isOpen _).mem_nhds (A.sub i hi)))
  have hf := Coordinates.analytic_pull ((A.hol _).contMDiffAt ((A.isOpen _).mem_nhds hi))
  have hn : (A.f i ∘ (chartAt E y).symm) (chartAt E y y) ≠ 0 := by
    rw [Function.comp_apply, (chartAt E y).left_inv (mem_chart_source E y)]
    exact A.nz _ _ hi
  exact hw.div hf hn

omit [NormedAddCommGroup F] [FiberBundle F V] [IsScalarTower ℝ ℂ E] in
theorem transition {i j : Y} (y : Y) (hi : (y : M) ∈ A.U i) (hj : (y : M) ∈ A.U j) :
    ∃ b : E → ℂ, AnalyticAt ℂ b (chartAt E y.val y.val) ∧
      ∀ᶠ z in 𝓝 (chartAt E y.val y.val),
        Patching.t A j i ((chartAt E y.val).symm z) =
          1 + (P.equation A i ((chartAt E y.val).symm z)) ^ q * b z := by
  obtain ⟨b,hb,he⟩ := Patching.t_factor_on A y hj hi (L.isOpen _) (A.sub i hi)
    (P.hol _) (P.ideal _ y (A.sub i hi))
  have hf := Coordinates.analytic_pull ((A.hol _).contMDiffAt ((A.isOpen _).mem_nhds hi))
  refine ⟨_,(hf.pow q).mul (Coordinates.analytic_pull hb), ?_⟩
  filter_upwards [Coordinates.pull_eventually E y.val he,
    Coordinates.pull_eventually E y.val ((A.isOpen i).eventually_mem hi)] with z hz hzi
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  rw [hz, equation, div_pow]
  have hn := pow_ne_zero q (A.nz i _ hzi)
  field_simp

/-- A representation of the *global* metric in one coordinate chart,
including the order of the complex potential before taking real parts. -/
theorem local_potential (hq : 0 < q) (y : Y) (hy : σ y = 0) :
    let e := chartAt E y.val
    ∃ w f a : E → ℂ, AnalyticAt ℂ w (e y) ∧ ContDiffAt ℝ ∞ a (e y) ∧
      (∀ᶠ z in 𝓝 (e y), f z = w z ^ q * a z) ∧
      ∀ᶠ z in 𝓝 (e y), (P.metric A R).metricNorm (e.symm z) (σ (e.symm z)) ^ 2 =
        Real.exp (2 * (f z).re) * ‖w z‖ ^ 2 := by
  intro e
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (A.cover y.property)
  let w := P.equation A i ∘ e.symm
  let ρ : ↥A.active → E → ℝ := fun k => R.ρ k ∘ e.symm
  let t : ↥A.active → E → ℂ := fun k => Patching.t A k.val i ∘ e.symm
  have hw : AnalyticAt ℂ w (e y) := P.analytic_equation A hi
  have hz : w (e y) = 0 := by
    rw [show w (e y) = P.equation A i y from congrArg (P.equation A i) (e.left_inv (mem_chart_source E _))]
    have hh := P.section_coeff A hi
    rw [hy, h.metricNorm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    simpa using (mul_eq_zero.mp hh.symm).resolve_left (P.coeff_pos A hi).ne'
  have ht (k : ↥A.active) : (∀ᶠ z in 𝓝 (e y), ρ k z = 0) ∨
      ∃ a : E → ℂ, AnalyticAt ℂ a (e y) ∧
        ∀ᶠ z in 𝓝 (e y), Complex.log (t k z) = w z ^ q * a z := by
    by_cases hk : y.val ∈ tsupport (R.ρ k)
    · obtain ⟨b,hb,he⟩ := P.transition A y hi (R.sub k hk)
      exact Or.inr (Weights.log_factor hq hw hz hb he)
    · exact Or.inl (Coordinates.pull_eventually E y.val (notMem_tsupport_iff_eventuallyEq.mp hk))
  obtain ⟨a,ha,he⟩ := Weights.potential_factor ρ t
    (fun k => Coordinates.smooth_pull (R.smooth k y)) ht
  refine ⟨w,Weights.potential ρ t,a,hw,ha,he,?_⟩
  filter_upwards [Coordinates.pull_eventually E y.val ((A.isOpen i).eventually_mem hi),
    Coordinates.pull_eventually E y.val (R.one y y.property)] with z hzi hsum
  exact P.section_metric A R hzi hsum

end Presentation

/-- The logarithmic norm of the global canonical section in a fixed chart. -/
def ψ (E : Type) [TopologicalSpace E] [ChartedSpace E M]
    (g : ContinuousMetric F V) (σ : ∀ y, V y) (y : M) :=
  Metric.logWeight g σ (chartAt E y).symm

/-- These are operators on functions on the coordinate space. Only
off-center values are used for the derivatives of the logarithmic norm. -/
def T (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] (g : ContinuousMetric F V)
    (σ : ∀ y, V y) (y x : M) :=
  Connection.ddc (ψ E g σ y) (chartAt E y x)

def G (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (g : ContinuousMetric F V) (σ : ∀ y, V y) (y x : M) :=
  fderiv ℝ (ψ E g σ y) (chartAt E y x)

def ChartBound (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [ChartedSpace E M]
    (g : ContinuousMetric F V) (σ : ∀ y, V y) (μ : ℕ) (y x : M) (C : ℝ) : Prop :=
  x ∈ (chartAt E y).source ∧ ∀ s : ℝ, σ x ≠ 0 →
    |(-Real.log (g.metricNorm x (σ x) ^ 2)) - s| ≤ 3 →
      ‖G E g σ y x‖ ^ 2 ≤ C * Real.exp s ∧
      ‖T E g σ y x‖ ≤ C * Real.exp (-(μ : ℝ) * s)

namespace Presentation
variable [FiniteDimensional ℂ E] (P : Presentation D L h σ)
    (A : Assembly.Adapted L D (2 * μ + 1)) (R : Partition A)

/-- Equation (4.11) near an arbitrary, possibly singular point.
The local equation is never differentiated in a denominator at a zero. -/
theorem chart_bound (y : Y) (hy : σ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 y.val, ChartBound E (P.metric A R) σ μ y x C := by
  let e := chartAt E y.val
  let p := e y
  let g := P.metric A R
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨w,f,a,hw,ha,he,hr⟩ := P.local_potential A R (Nat.succ_pos _) y hy
  have hnear : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ w z ∧ ContDiffAt ℝ 2 a z ∧
      (∀ᶠ u in 𝓝 z, f u = w u ^ (2 * μ + 1) * a u) ∧
      (∀ᶠ u in 𝓝 z, g.metricNorm (e.symm u) (σ (e.symm u)) ^ 2 =
        Real.exp (2 * (f u).re) * ‖w u‖ ^ 2) :=
    hw.eventually_analyticAt.and (((ha.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by norm_num)).and
      ((eventually_eventually_nhds.mpr he).and (eventually_eventually_nhds.mpr hr)))
  obtain ⟨U,hu,ho,hp⟩ := mem_nhds_iff.mp hnear
  obtain ⟨K,hc,hK,hku⟩ := exists_compact_subset ho hp
  have hsub := hku.trans hu
  obtain ⟨C,hC,hb⟩ := Connection.band_bounds (w := w) (F := f) μ hc
    (fun _ hz => (hsub hz).1)
    (fun _ hz => ⟨a,(hsub hz).2.1,(hsub hz).2.2.1⟩)
  refine ⟨C,hC,?_⟩
  have hm : y.val ∈ e.source := mem_chart_source _ _
  filter_upwards [e.open_source.mem_nhds hm, (e.continuousAt hm).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hK)]
    with x hx hKx
  refine ⟨hx,fun s hn hs => ?_⟩
  have hxK : e x ∈ K := hKx
  obtain ⟨hw',ha',he',hr'⟩ := hsub hxK
  have hnw : w (e x) ≠ 0 := by
    have hsq := hr'.self_of_nhds
    rw [e.left_inv hx] at hsq
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hsq
    exact (pow_pos (g.metricNorm_pos x _ hn) 2).ne' hsq
  have heq : ψ E g σ y =ᶠ[𝓝 (e x)] Curvature.weight w (Connection.metricWeight f) := by
    filter_upwards [hr', hw'.continuousAt.eventually_ne hnw] with z hz hnz
    change -Real.log (g.metricNorm (e.symm z) (σ (e.symm z)) ^ 2) = _
    rw [hz, Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hnz)),
      Real.log_exp, Curvature.weight, Connection.metricWeight]
    ring
  have hs' : e x ∈ Mass.band (Curvature.weight w (Connection.metricWeight f)) s := by
    change |Curvature.weight w (Connection.metricWeight f) (e x) - s| ≤ 3
    rw [← heq.eq_of_nhds]
    change |(-Real.log (g.metricNorm (e.symm (e x)) (σ (e.symm (e x))) ^ 2)) - s| ≤ 3
    rw [e.left_inv hx]
    exact hs
  have hd := Connection.theta_eq_ddc_weight hw' hnw
    (Connection.contDiffAt_of_factor hw' ha' he')
  change ‖fderiv ℝ (ψ E g σ y) (e x)‖ ^ 2 ≤ _ ∧ ‖Connection.ddc (ψ E g σ y) (e x)‖ ≤ _
  rw [heq.fderiv_eq, Connection.ddc_congr heq, ← hd]
  exact hb s _ hxK hnw hs'

end Presentation

section Compact
variable {N : Type} [TopologicalSpace N] {Z : Set N}

/-- A single constant and a finite family of charts work throughout
a neighborhood. The auxiliary chart radius may also vary with the center. -/
theorem finite_constants (hZ : IsCompact Z) (r : Z → ℝ)
    (P : Z → N → ℝ → Prop) (hm : ∀ y x a b, a ≤ b → P y x a → P y x b)
    (hl : ∀ y : Z, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ x in 𝓝 y.val, P y x c) :
    ∃ (s : Finset Z) (C : ℝ), 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ Z,
      ∃ y ∈ s, r y ≤ C ∧ P y x C := by
  choose c hc hp using hl
  choose U hU ho hy using fun y => mem_nhds_iff.mp (hp y)
  obtain ⟨s,hs⟩ := hZ.elim_finite_subcover U ho (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, hy _⟩)
  let C := ∑ y ∈ s, max (c y) (r y)
  have hn (y : Z) : 0 ≤ max (c y) (r y) := (hc y).trans (le_max_left _ _)
  refine ⟨s,C, Finset.sum_nonneg (fun y _ => hn y), ?_⟩
  have hn' : (⋃ y ∈ s, U y) ∈ 𝓝ˢ Z :=
    (isOpen_biUnion fun i _ => ho i).mem_nhdsSet.mpr hs
  filter_upwards [hn'] with x hx
  obtain ⟨y,hy',hxy⟩ := mem_iUnion₂.mp hx
  have hle : max (c y) (r y) ≤ C := Finset.single_le_sum (fun i _ => hn i) hy'
  exact ⟨y,hy',(le_max_right _ _).trans hle,
    hm _ _ _ _ ((le_max_left _ _).trans hle) (hU y hxy)⟩
end Compact

namespace Presentation

/-- Simultaneous estimates for any additional system of chart neighborhoods.
The choice of coordinates and the bound are independent of the band height. -/
theorem uniform [FiniteDimensional ℂ E] (P : Presentation D L h σ)
    (A : Assembly.Adapted L D (2 * μ + 1)) (R : Partition A)
    (hY : IsCompact Y) (hz : ∀ y : Y, σ y = 0)
    (U : Y → Set M) (hU : ∀ y : Y, U y ∈ 𝓝 y.val) (r : Y → ℝ) :
    ∃ (s : Finset Y) (C : ℝ), 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ Y,
      ∃ y ∈ s, r y ≤ C ∧ x ∈ U y ∧ ChartBound E (P.metric A R) σ μ y x C := by
  apply finite_constants hY r
    (fun y x c => x ∈ U y ∧ ChartBound E (P.metric A R) σ μ y x c)
  · rintro y x a b hab ⟨hu,hc,h⟩
    refine ⟨hu,hc,fun t hn ht => ?_⟩
    obtain ⟨hg,hθ⟩ := h t hn ht
    exact ⟨hg.trans (mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le),
      hθ.trans (mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le)⟩
  · intro y
    obtain ⟨C,hC,hb⟩ := P.chart_bound A R y (hz y)
    exact ⟨C,hC,(eventually_mem_set.mpr (hU y)).and hb⟩
end Presentation

end DivisorNeighborhoods.Gluing
