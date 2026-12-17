module

public import Bridges.ManifoldMetric

/-!
# Extension of the normalized curvature across the divisor

For μ > 0, the curvature in a chart is determined by its punctured
logarithmic weight together with zero values on the support. We identify
this extension with the curvature of a smooth local potential, including
at singular points and points of higher multiplicity.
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
  {m μ : ℕ} {D : Jet.DivisorData (E := E) Y m}
variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F]
  [FiberBundle F V]
  {h : ContinuousMetric F V} {σ : ∀ y, V y}

/-- Extend the normalized curvature by zero at the zeros of the section. -/
def extendedCurvature (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] (g : ContinuousMetric F V) (σ : ∀ y, V y)
    (y : M) (z : E) : E [⋀^Fin 2]→L[ℝ] ℂ := by
  classical
  exact if σ ((chartAt E y).symm z) = 0 then 0 else Connection.ddc (ψ E g σ y) z

omit [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [FiberBundle F V] in
theorem extendedCurvature_zero (g : ContinuousMetric F V) {y : M} {z : E}
    (hz : σ ((chartAt E y).symm z) = 0) :
    extendedCurvature E g σ y z = 0 := by
  classical
  exact ite_eq_left hz

omit [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [FiberBundle F V] in
theorem extendedCurvature_off (g : ContinuousMetric F V) {y : M} {z : E}
    (hz : σ ((chartAt E y).symm z) ≠ 0) :
    extendedCurvature E g σ y z = Connection.ddc (ψ E g σ y) z := by
  classical
  exact ite_eq_right hz

/-- Only a local C² quotient is needed for vanishing at a single point. -/
theorem theta_zero {w f a : E → ℂ} {p : E} (hμ : 0 < μ) (hw : AnalyticAt ℂ w p)
    (ha : ContDiffAt ℝ 2 a p) (he : ∀ᶠ z in 𝓝 p, f z = w z ^ (2 * μ + 1) * a z)
    (hp : w p = 0) : Connection.theta f p = 0 := by
  obtain ⟨C, _, hb⟩ := Connection.curvature_bound (w := w) (F := f) μ (isCompact_singleton
    (x := p)) (by simpa using hw) (by simpa using (show ∃ b : E → ℂ,
      ContDiffAt ℝ 2 b p ∧ ∀ᶠ z in 𝓝 p, f z = w z ^ (2 * μ + 1) * b z from ⟨a, ha, he⟩))
  have h := hb p (mem_singleton p)
  rw [hp, norm_zero, zero_pow (by positivity : 2 * μ ≠ 0), mul_zero] at h
  exact norm_le_zero_iff.mp h

omit [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [FiberBundle F V] in
/-- Off-center the metric is given by a punctured logarithm. On the
center the vanishing estimate supplies the value without differentiating
that logarithm. -/
theorem extendedCurvature_eq_theta {w f a : E → ℂ} {y : M} {p : E}
    (g : ContinuousMetric F V) (hμ : 0 < μ)
    (hw : AnalyticAt ℂ w p) (ha : ContDiffAt ℝ 2 a p)
    (he : ∀ᶠ z in 𝓝 p, f z = w z ^ (2 * μ + 1) * a z)
    (hr : ∀ᶠ z in 𝓝 p, g.metricNorm ((chartAt E y).symm z) (σ ((chartAt E y).symm z)) ^ 2 =
      Real.exp (2 * (f z).re) * ‖w z‖ ^ 2) :
    extendedCurvature E g σ y p = Connection.theta f p ∧
      (σ ((chartAt E y).symm p) ≠ 0 → ContDiffAt ℝ 2 (ψ E g σ y) p) := by
  have hs := hr.self_of_nhds
  by_cases hz : σ ((chartAt E y).symm p) = 0
  · rw [hz, g.metricNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    have hv := (mul_eq_zero.mp hs.symm).resolve_left (Real.exp_pos _).ne'
    have hw₀ : w p = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hv)
    exact ⟨(extendedCurvature_zero g hz).trans (theta_zero hμ hw ha he hw₀).symm,
      fun hn => (hn hz).elim⟩
  have hn : w p ≠ 0 := by
    intro hp
    rw [hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hs
    exact (pow_pos (g.metricNorm_pos _ _ hz) 2).ne' hs
  have heq : ψ E g σ y =ᶠ[𝓝 p] Curvature.weight w (Connection.metricWeight f) := by
    filter_upwards [hr, hw.continuousAt.eventually_ne hn] with z hrz hnz
    change -Real.log (g.metricNorm ((chartAt E y).symm z) (σ ((chartAt E y).symm z)) ^ 2) = _
    rw [hrz, Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hnz)),
      Real.log_exp, Curvature.weight, Connection.metricWeight]
    ring
  have hf := Connection.contDiffAt_of_factor hw ha he
  constructor
  · rw [extendedCurvature_off g hz, Connection.ddc_congr heq,
      Connection.theta_eq_ddc_weight hw hn hf]
  · intro _
    obtain ⟨G, hg, hg'⟩ := Connection.exists_log_weight hw hn
    apply (Connection.contDiffAt_metricWeight
      (hf.add hg.restrictScalars.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [heq, hg'] with z hz' hgz
    rw [hz', Curvature.weight, Connection.metricWeight, Real.log_pow, Connection.metricWeight,
      Complex.add_re, hgz]
    push_cast
    ring

namespace Presentation

variable [FiniteDimensional ℂ E] (P : Presentation D L h σ)
    (A : Assembly.Adapted L D (2 * μ + 1)) (R : Partition A)

/-- A local smooth potential for the *extended* curvature of the bundle
metric. The equality holds on a whole neighborhood of the center. -/
theorem curvature_potential (hμ : 0 < μ) (y : Y) (hy : σ y = 0) :
    let e := chartAt E y.val
    let g := P.metric A R
    ∃ f : E → ℂ, ContDiffAt ℝ ∞ f (e y) ∧
      extendedCurvature E g σ y =ᶠ[𝓝 (e y)] Connection.theta f ∧
      ∀ᶠ z in 𝓝 (e y), σ (e.symm z) ≠ 0 → ContDiffAt ℝ 2 (ψ E g σ y) z := by
  intro e g
  obtain ⟨w, f, a, hw, ha, he, hr⟩ := P.local_potential A R (Nat.succ_pos _) y hy
  have hf : ContDiffAt ℝ ∞ f (e y) :=
    ((hw.pow _).restrictScalars.contDiffAt.mul ha).congr_of_eventuallyEq he
  have h₂ : ContDiffAt ℝ 2 a (e y) := ha.of_le (by simp)
  have hh : ∀ᶠ z in 𝓝 (e y), extendedCurvature E g σ y z = Connection.theta f z ∧
      (σ (e.symm z) ≠ 0 → ContDiffAt ℝ 2 (ψ E g σ y) z) := by
    filter_upwards [hw.eventually_analyticAt, h₂.eventually (by norm_num),
      eventually_eventually_nhds.mpr he, eventually_eventually_nhds.mpr hr]
      with z hwz haz hez hrz
    exact extendedCurvature_eq_theta g hμ hwz haz hez hrz
  exact ⟨f, hf, hh.mono (fun _ hz => hz.1), hh.mono (fun _ hz => hz.2)⟩

end Presentation

section Changes

variable [FiniteDimensional ℂ E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Oka's scalar result applied in basis coordinates. -/
private theorem analytic_vector {f : E → E} {p : E}
    (hf : ContDiffAt ℂ ∞ f p) : AnalyticAt ℂ f p := by
  let b := Module.finBasis ℂ E
  let g (i : Fin (Module.finrank ℂ E)) := (b.coord i).toContinuousLinearMap ∘ f
  have hg (i : Fin (Module.finrank ℂ E)) : AnalyticAt ℂ (g i) p := by
    have ht : ContDiffAt ℂ 1 (g i) p :=
      (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp p (hf.of_le (by simp))
    obtain ⟨U, hu, ho, hp⟩ := mem_nhds_iff.mp (ht.eventually (by simp))
    apply Oka.Cauchy.analyticOnNhd_of_differentiableOn ho _ _ hp
    intro z hz
    exact ((show ContDiffAt ℂ 1 (g i) z from hu hz).differentiableAt
      one_ne_zero).differentiableWithinAt
  have hs : AnalyticAt ℂ (fun z => ∑ i, g i z • b i) p :=
    Finset.analyticAt_fun_sum (f := fun i z => g i z • b i) _ fun i _ =>
      (hg i).smul analyticAt_const
  apply hs.congr
  exact Eventually.of_forall (fun z => b.sum_repr (f z))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem analytic_change {x y u : M} (hx : u ∈ (chartAt E x).source)
    (hy : u ∈ (chartAt E y).source) :
    AnalyticAt ℂ (chartAt E y ∘ (chartAt E x).symm) (chartAt E x u) := by
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x).symm (chartAt E x u) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source hx))
  have ht : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E y)
      ((chartAt E x).symm (chartAt E x u)) := by
    rw [(chartAt E x).left_inv hx]
    exact contMDiffOn_chart.contMDiffAt ((chartAt E y).open_source.mem_nhds hy)
  exact analytic_vector (contMDiffAt_iff_contDiffAt.mp (ht.comp _ hs))

omit [IsManifold 𝓘(ℂ,E) ∞ M] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [FiberBundle F V] in
theorem ψ_change {x y u : M} (g : ContinuousMetric F V) (σ : ∀ y, V y)
    (hx : u ∈ (chartAt E x).source) (hy : u ∈ (chartAt E y).source) :
    ψ E g σ x =ᶠ[𝓝 (chartAt E x u)] ψ E g σ y ∘ (chartAt E y ∘ (chartAt E x).symm) := by
  have ht := ((chartAt E x).continuousAt_symm ((chartAt E x).map_source hx)).tendsto
  rw [(chartAt E x).left_inv hx] at ht
  filter_upwards [ht.eventually ((chartAt E y).open_source.eventually_mem hy)] with z hz
  change -Real.log (g.metricNorm _ (σ ((chartAt E x).symm z)) ^ 2) =
    -Real.log (g.metricNorm _ (σ ((chartAt E y).symm (chartAt E y ((chartAt E x).symm z)))) ^ 2)
  rw [(chartAt E y).left_inv hz]

omit [NormedAddCommGroup F] [FiberBundle F V] in
/-- Transformation law on chart overlaps. The regularity of the logarithmic
norm is used solely where the canonical section does not vanish. -/
theorem extendedCurvature_pullback {x y u : M} (g : ContinuousMetric F V)
    (hx : u ∈ (chartAt E x).source) (hy : u ∈ (chartAt E y).source)
    (hs : σ u ≠ 0 → ContDiffAt ℝ 2 (ψ E g σ y) (chartAt E y u)) :
    extendedCurvature E g σ x (chartAt E x u) =
      (extendedCurvature E g σ y (chartAt E y u)).compContinuousLinearMap
        (fderiv ℝ (chartAt E y ∘ (chartAt E x).symm) (chartAt E x u)) := by
  have hx' := (chartAt E x).left_inv hx
  have hy' := (chartAt E y).left_inv hy
  by_cases hz : σ u = 0
  · have hx₀ : σ ((chartAt E x).symm (chartAt E x u)) = 0 := by rw [hx', hz]
    have hy₀ : σ ((chartAt E y).symm (chartAt E y u)) = 0 := by rw [hy', hz]
    rw [extendedCurvature_zero g hx₀, extendedCurvature_zero g hy₀]
    rfl
  have hxn : σ ((chartAt E x).symm (chartAt E x u)) ≠ 0 := by
    rw [hx']
    exact hz
  have hyn : σ ((chartAt E y).symm (chartAt E y u)) ≠ 0 := by
    rw [hy']
    exact hz
  let φ := chartAt E y ∘ (chartAt E x).symm
  have he : φ (chartAt E x u) = chartAt E y u := by simp [φ, hx']
  have hw : ψ E g σ x =ᶠ[𝓝 (chartAt E x u)] ψ E g σ y ∘ φ := ψ_change g σ hx hy
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hψ : ContDiffAt ℝ 2 (ψ E g σ y) (φ (chartAt E x u)) := he.symm ▸ hs hz
  have hφ : AnalyticAt ℂ φ (chartAt E x u) := analytic_change hx hy
  rw [extendedCurvature_off g hxn, extendedCurvature_off g hyn, Connection.ddc_congr hw,
    Connection.ddc_pullback hφ hψ, he]

namespace Presentation

variable (P : Presentation D L h σ)
    (A : Assembly.Adapted L D (2 * μ + 1)) (R : Partition A)

/-- In a neighborhood of each center point, all pairs of overlapping
charts have the same curvature after holomorphic change of coordinates. -/
theorem curvature_on_overlaps (hμ : 0 < μ) (y : Y) (hy : σ y = 0) :
    let g := P.metric A R
    ∀ᶠ u in 𝓝 y.val, ∀ x v : M, u ∈ (chartAt E x).source → u ∈ (chartAt E v).source →
      extendedCurvature E g σ x (chartAt E x u) =
        (extendedCurvature E g σ v (chartAt E v u)).compContinuousLinearMap
          (fderiv ℝ (chartAt E v ∘ (chartAt E x).symm) (chartAt E x u)) := by
  intro g
  let e := chartAt E y.val
  obtain ⟨_, _, _, hs⟩ := P.curvature_potential A R hμ y hy
  have hm : y.val ∈ e.source := mem_chart_source E _
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  filter_upwards [e.open_source.eventually_mem hm, (e.continuousAt hm).eventually hs]
    with u hu hsu x v hx hv
  apply extendedCurvature_pullback g hx hv
  intro hn
  have hφ := analytic_change hv hu
  have hp : ContDiffAt ℝ 2 (ψ E g σ y) ((e ∘ (chartAt E v).symm) (chartAt E v u)) := by
    rw [Function.comp_apply, (chartAt E v).left_inv hv]
    apply hsu
    rw [e.left_inv hu]
    exact hn
  exact (hp.comp _ hφ.restrictScalars.contDiffAt).congr_of_eventuallyEq (ψ_change g σ hv hu)

/-- Near any center point the curvature transforms as a 2-form in
*every* overlapping chart, including at zeros of the canonical section. -/
theorem curvature_change (hμ : 0 < μ) (y : Y) (hy : σ y = 0) :
    let g := P.metric A R
    ∀ᶠ u in 𝓝 y.val, ∀ x : M, u ∈ (chartAt E x).source →
      extendedCurvature E g σ x (chartAt E x u) =
        (extendedCurvature E g σ y (chartAt E y.val u)).compContinuousLinearMap
          (fderiv ℝ (chartAt E y.val ∘ (chartAt E x).symm) (chartAt E x u)) := by
  intro g
  filter_upwards [P.curvature_on_overlaps A R hμ y hy,
    (chartAt E y.val).open_source.eventually_mem (mem_chart_source E y.val)] with u hu hm x hx
  exact hu x y hx hm

/-- Local potentials in an arbitrary chart are obtained by holomorphic
pullback, without any separate extension argument on its zero set. -/
theorem curvature_in_chart (hμ : 0 < μ) (y : Y) (hy : σ y = 0)
    {x : M} (hx : y.val ∈ (chartAt E x).source) :
    ∃ f : E → ℂ, ContDiffAt ℝ ∞ f (chartAt E x y) ∧
      extendedCurvature E (P.metric A R) σ x =ᶠ[𝓝 (chartAt E x y)] Connection.theta f := by
  let g := P.metric A R
  let e := chartAt E y.val
  let b := chartAt E x
  let φ := e ∘ b.symm
  have hm : y.val ∈ e.source := mem_chart_source E _
  have hφ : AnalyticAt ℂ φ (b y) := analytic_change hx hm
  have hφy : φ (b y) = e y := by simp [φ, b, (chartAt E x).left_inv hx]
  obtain ⟨f, hf, he, _⟩ := P.curvature_potential A R hμ y hy
  have hf' : ContDiffAt ℝ ∞ f (φ (b y)) := hφy.symm ▸ hf
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  refine ⟨f ∘ φ, hf'.comp _ hφ.restrictScalars.contDiffAt, ?_⟩
  have ht : Tendsto b.symm (𝓝 (b y)) (𝓝 y.val) := by
    have ht' := (b.continuousAt_symm (b.map_source hx)).tendsto
    rwa [b.left_inv hx] at ht'
  have hp : Tendsto φ (𝓝 (b y)) (𝓝 (e y)) := hφy ▸ hφ.continuousAt.tendsto
  have h₂ : ContDiffAt ℝ 2 f (e y) := hf.of_le (by simp)
  filter_upwards [ht.eventually (P.curvature_change A R hμ y hy),
    b.open_target.eventually_mem (b.map_source hx), hp.eventually he,
    hp.eventually (h₂.eventually (by norm_num)), hφ.eventually_analyticAt]
    with z hz hzt hez h₂z hφz
  have hc : extendedCurvature E g σ x (b (b.symm z)) =
      (extendedCurvature E g σ y (φ z)).compContinuousLinearMap
        (fderiv ℝ φ (b (b.symm z))) := hz x (b.map_target hzt)
  rw [b.right_inv hzt] at hc
  rw [hc, hez, Connection.theta_pullback hφz h₂z]

/-- Intrinsic regularity in charts at any center point. -/
theorem smooth_closed_in_chart (hμ : 0 < μ) (y : Y) (hy : σ y = 0)
    {x : M} (hx : y.val ∈ (chartAt E x).source) :
    let θ := extendedCurvature E (P.metric A R) σ x
    θ (chartAt E x y) = 0 ∧ ContDiffAt ℝ ∞ θ (chartAt E x y) ∧
      ∀ᶠ z in 𝓝 (chartAt E x y), extDeriv θ z = 0 := by
  intro θ
  obtain ⟨f, hf, he⟩ := P.curvature_in_chart A R hμ y hy hx
  refine ⟨extendedCurvature_zero _ ?_, (Connection.smooth_theta hf).congr_of_eventuallyEq he, ?_⟩
  · rw [(chartAt E x).left_inv hx]
    exact hy
  · have h₃ : ContDiffAt ℝ 3 f (chartAt E x y) := hf.of_le (by simp)
    filter_upwards [he.extDeriv, h₃.eventually (by norm_num)] with z hz h₃z
    exact hz.trans (Connection.theta_closed h₃z)

/-- The normalized curvature extends smoothly with value zero at the
center. Its exterior derivative vanishes throughout a neighborhood. -/
theorem smooth_closed_across (hμ : 0 < μ) (y : Y) (hy : σ y = 0) :
    let e := chartAt E y.val
    let θ := extendedCurvature E (P.metric A R) σ y
    θ (e y) = 0 ∧ ContDiffAt ℝ ∞ θ (e y) ∧ ∀ᶠ z in 𝓝 (e y), extDeriv θ z = 0 :=
  P.smooth_closed_in_chart A R hμ y hy (mem_chart_source E y.val)

end Presentation

end Changes

end DivisorNeighborhoods.Gluing
