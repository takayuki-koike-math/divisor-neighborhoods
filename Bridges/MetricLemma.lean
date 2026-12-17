module

public import Bridges.ReferenceBounds
public import Bridges.Across

/-!
# Lemma 4.1 for the reference bundle and the given divisor equations

The conclusion concerns an actual Hermitian metric expressed as a smooth
positive multiple of the reference form. The extended curvature is given
in all charts meeting the center, with the corresponding transformation
law. The inequalities are tested on arbitrary vectors of length at most one.
-/

@[expose] public section
noncomputable section
open Set Filter Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff

namespace DivisorNeighborhoods.Gluing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem real_manifold (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (M : Type) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] : IsManifold 𝓘(ℝ,E) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  have ht := StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,E)) he hf
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at ht
  exact ContDiffOn.restrict_scalars ℝ ht.1

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {W : J → Set M} {L : Flat.LineCocycle (E := E) W} {m μ : ℕ}
  {X F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {σ : ∀ y, V y} {p : X → M} {h : ContinuousMetric F V} {K : Set M}
  {D : Jet.DivisorData (E := E) {y | σ y = 0} m}


omit [FiniteDimensional ℂ E] in
/-- The curvature of a smooth real weight is smooth and closed.
The equality of the two second derivatives is only used as a germ. -/
theorem smooth_ddc {a : E → ℝ} {z : E} (ha : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (Connection.ddc a) z ∧ extDeriv (Connection.ddc a) z = 0 := by
  let f := fun t => ((-1 / 2 * a t : ℝ) : ℂ)
  have hf : ContDiffAt ℝ ∞ f z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul ha)
  have he : Connection.metricWeight f = a := by
    funext t
    simp [Connection.metricWeight,f]
    ring
  have heq : Connection.ddc a =ᶠ[𝓝 z] Connection.theta f := by
    have h₂ : ContDiffAt ℝ 2 f z := hf.of_le (by simp)
    filter_upwards [h₂.eventually (by norm_num)] with t ht
    rw [Connection.theta_eq_ddc ht,he]
  exact ⟨(Connection.smooth_theta hf).congr_of_eventuallyEq heq,
    heq.extDeriv_eq.trans (Connection.theta_closed (hf.of_le (by simp)))⟩

namespace Presentation
variable (P : Presentation D L h σ) (a : Assembly.Adapted L D (2 * μ + 1)) (R : Partition a)
omit [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] [VectorBundle ℂ F V]

omit [FiniteDimensional ℂ E] in
theorem smooth_section {u : M} (hu : u ∈ ⋃ j, W j) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (fun x => (P.metric a R).metricNorm x (σ x) ^ 2) u := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hu
  have h₁ := (P.smooth j).contMDiffAt ((L.isOpen j).mem_nhds hj)
  have h₂ := Patching.real_smooth ((P.hol j).contMDiffAt ((L.isOpen j).mem_nhds hj))
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (P.w j u) := contDiffAt_id.norm_sq ℂ
  apply ((P.factor_smooth a R u).mul (h₁.mul (hn.contMDiffAt.comp u h₂))).congr_of_eventuallyEq
  filter_upwards [(L.isOpen j).eventually_mem hj] with x hx
  rw [P.metric_sq, P.section_sq j x hx]
  rfl

omit [FiniteDimensional ℂ E] in
theorem smooth_log {x u : M} (hu : u ∈ ⋃ j, W j)
    (hx : u ∈ (chartAt E x).source) (hne : σ u ≠ 0) :
    ContDiffAt ℝ ∞ (ψ E (P.metric a R) σ x) (chartAt E x u) := by
  let : IsManifold 𝓘(ℝ,E) ∞ M := real_manifold E M
  let e := chartAt E x
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm (e u) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hs := P.smooth_section a R hu
  let k := fun z => (P.metric a R).metricNorm z (σ z) ^ 2
  have hl : ContDiffAt ℝ ∞ Real.log (k u) :=
    Real.contDiffAt_log.mpr (pow_pos ((P.metric a R).metricNorm_pos _ _ hne) 2).ne'
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (Real.log ∘ k) u := hl.contMDiffAt.comp u hs
  have he' : e.symm (e u) = u := e.left_inv hx
  rw [← he'] at hh
  exact (hh.comp _ he).contDiffAt.neg

/-- Smoothness and closedness throughout the original open cover, including
both its punctured part and the singular support. -/
theorem smooth_on_cover (hμ : 0 < μ) {x u : M}
    (hu : u ∈ ⋃ j, W j) (hx : u ∈ (chartAt E x).source) :
    let θ := extendedCurvature E (P.metric a R) σ x
    ContDiffAt ℝ ∞ θ (chartAt E x u) ∧ extDeriv θ (chartAt E x u) = 0 := by
  intro θ
  by_cases hn : σ u = 0
  · obtain ⟨_,hs,hc⟩ := P.smooth_closed_in_chart a R hμ ⟨u,hn⟩ hn hx
    exact ⟨hs,hc.self_of_nhds⟩
  let g := P.metric a R
  let e := chartAt E x
  have ht := (e.continuousAt_symm (e.map_source hx)).tendsto
  rw [e.left_inv hx] at ht
  have hg := (P.smooth_section a R hu).continuousAt.eventually_ne
    (pow_pos (g.metricNorm_pos u _ hn) 2).ne'
  have heq : θ =ᶠ[𝓝 (e u)] Connection.ddc (ψ E g σ x) := by
    filter_upwards [ht.eventually hg] with z hz
    apply extendedCurvature_off
    intro h0
    apply hz
    rw [h0, ContinuousMetric.metricNorm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨hs,hc⟩ := smooth_ddc (P.smooth_log a R hu hx hn)
  exact ⟨hs.congr_of_eventuallyEq heq,heq.extDeriv_eq.trans hc⟩
end Presentation

variable [T2Space M] [SigmaCompactSpace M]

/-- One finite jet suffices. In particular the infinite-type premise
of Lemma 4.1 can be used separately for each fixed μ. -/
theorem lemma_4_1 (P : Presentation D L h σ)
    (τ : Flat.CenterGenerator {y | σ y = 0} L)
    (hY : IsCompact {y | σ y = 0}) (hc : {y | σ y = 0} ⊆ ⋃ i, W i)
    (hK : IsCompact K) (hpK : ∀ x, p x ∈ K) (hne : ∀ x, σ (p x) ≠ 0)
    (lengths : ∀ y : {y | σ y = 0}, Coefficients.Length E y.val) (hμ : 0 < μ)
    (jet : Assembly.Extension τ (Ideals.orderFor m μ)) :
    ∃ (g : ContinuousMetric F V) (r : M → ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r ∧
      (∀ z, 0 < r z) ∧ (∀ z v, g.metricNorm z v ^ 2 = r z * h.metricNorm z v ^ 2) ∧
      (∀ u ∈ ⋃ j, W j, ∀ x : M, u ∈ (chartAt E x).source →
        let θ := extendedCurvature E g σ x
        ContDiffAt ℝ ∞ θ (chartAt E x u) ∧ extDeriv θ (chartAt E x u) = 0) ∧
      (∀ y : {y | σ y = 0}, ∀ x : M, y.val ∈ (chartAt E x).source →
        extendedCurvature E g σ x (chartAt E x y) = 0) ∧
      (∀ y : {y | σ y = 0}, ∀ᶠ u in 𝓝 y.val, ∀ x v : M,
        u ∈ (chartAt E x).source → u ∈ (chartAt E v).source →
        extendedCurvature E g σ x (chartAt E x u) =
          (extendedCurvature E g σ v (chartAt E v u)).compContinuousLinearMap
            (fderiv ℝ (chartAt E v ∘ (chartAt E x).symm) (chartAt E x u))) ∧
      ∃ (s : Finset {y | σ y = 0}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ᶠ x in Metric.nearZeros σ p, ∃ y ∈ s, p x ∈ (chartAt E y.val).source ∧
        c * Metric.radius h σ p x ^ 2 ≤ Real.exp (-Metric.logWeight g σ p x) ∧
        Real.exp (-Metric.logWeight g σ p x) ≤ C * Metric.radius h σ p x ^ 2 ∧
        (∀ v : E, (lengths y).size (p x) v ≤ 1 →
          ‖G E g σ y (p x) v‖ ^ 2 ≤ C * (Metric.radius h σ p x ^ 2)⁻¹) ∧
        (∀ v : Fin 2 → E, (∀ k, (lengths y).size (p x) (v k) ≤ 1) →
          ‖T E g σ y (p x) v‖ ≤ C * Metric.radius h σ p x ^ (2 * μ)) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : IsManifold 𝓘(ℝ,E) ∞ M := real_manifold E M
  obtain ⟨a⟩ := Assembly.adapted_of_extension D hc hY jet
  obtain ⟨R⟩ := exists_partition hY a
  exact ⟨P.metric a R, _, P.factor_smooth a R, fun _ => Real.exp_pos _, P.metric_sq a R,
    fun _ hu _ hx => P.smooth_on_cover a R hμ hu hx,
    fun y _ hx => (P.smooth_closed_in_chart a R hμ y y.property hx).1,
    fun y => P.curvature_on_overlaps a R hμ y y.property,
    P.reference_bounds_unit a R hY hK hpK hne lengths⟩

end DivisorNeighborhoods.Gluing
