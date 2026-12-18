module

public import Bridges.MetricLemma

/-!
# Smooth local quotients for the connection in Lemma 4.1

Use a common neighborhood for smoothness in *all* orders. A statement of
infinite differentiability at a single point alone would not give this.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Weights
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {p : E} {q : ℕ} {w : E → ℂ}

theorem potential_factor_near (ρ : J → E → ℝ) (t : J → E → ℂ)
    (hρ : ∀ i, ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (ρ i) z)
    (ht : ∀ i, (∀ᶠ z in 𝓝 p, ρ i z = 0) ∨
      ∃ a : E → ℂ, AnalyticAt ℂ a p ∧ ∀ᶠ z in 𝓝 p,
        Complex.log (t i z) = w z ^ q * a z) :
    ∃ f : E → ℂ, (∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z) ∧
      ∀ᶠ z in 𝓝 p, potential ρ t z = w z ^ q * f z := by
  have hs (i : J) : ∃ a : E → ℂ, (∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ a z) ∧
      ∀ᶠ z in 𝓝 p, (ρ i z : ℂ) * Complex.log (t i z) = w z ^ q * a z := by
    rcases ht i with hi | ⟨a,ha,hi⟩
    · refine ⟨fun _ => 0,.of_forall fun _ => contDiffAt_const,?_⟩
      filter_upwards [hi] with z hz
      simp [hz]
    · refine ⟨fun z => (ρ i z : ℂ) * a z,?_,?_⟩
      · filter_upwards [hρ i,ha.eventually_analyticAt] with z hr hz
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr).mul hz.restrictScalars.contDiffAt
      · filter_upwards [hi] with z hz
        rw [hz, mul_left_comm]
  choose a ha he using hs
  refine ⟨fun z => ∑ i, a i z,?_,?_⟩
  · filter_upwards [eventually_all.mpr ha] with z hz
    exact ContDiffAt.sum (fun i _ => hz i)
  · filter_upwards [eventually_all.mpr he] with z hz
    simp [potential, Finset.mul_sum, hz]

end DivisorNeighborhoods.Weights

namespace DivisorNeighborhoods.Gluing.Partition
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W}
    {m q : ℕ} {D : Jet.DivisorData (E := E) Y m} {A : Assembly.Adapted L D q}
    (R : Partition A)

def potential (i : Y) : M → ℂ :=
  Weights.potential R.ρ (fun k => Patching.t A k.val i)

omit [FiniteDimensional ℂ E] in
theorem smooth_partition (y : M) (k : ↥A.active) :
    ∀ᶠ z in 𝓝 (chartAt E y y), ContDiffAt ℝ ∞ (R.ρ k ∘ (chartAt E y).symm) z := by
  let : IsManifold 𝓘(ℝ,E) ∞ M := real_manifold E M
  let e := chartAt E y
  filter_upwards [e.open_target.eventually_mem (e.map_source (mem_chart_source E y))] with z hz
  exact ((R.smooth k (e.symm z)).comp z
    (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hz))).contDiffAt

variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [FiberBundle F V]
    {h : ContinuousMetric F V} {σ : ∀ y, V y} (P : Presentation D L h σ)

omit [NormedAddCommGroup F] [FiberBundle F V] in
theorem factor (hq : 0 < q) (y : Y) (hy : σ y = 0) {i : Y} (hi : y.val ∈ A.U i) :
    let e := chartAt E y.val
    ∃ a : E → ℂ, (∀ᶠ z in 𝓝 (e y), ContDiffAt ℝ ∞ a z) ∧
      ∀ᶠ z in 𝓝 (e y), R.potential i (e.symm z) = P.equation A i (e.symm z) ^ q * a z := by
  intro e
  let w := P.equation A i ∘ e.symm
  have hw : AnalyticAt ℂ w (e y) := P.analytic_equation A hi
  have hz : w (e y) = 0 := by
    rw [show w (e y) = P.equation A i y from congrArg (P.equation A i) (e.left_inv (mem_chart_source E _))]
    have hh := P.section_coeff A hi
    rw [hy, h.metricNorm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    simpa using (mul_eq_zero.mp hh.symm).resolve_left (P.coeff_pos A hi).ne'
  apply Weights.potential_factor_near (w := w) (q := q)
    (fun k => R.ρ k ∘ e.symm) (fun k => Patching.t A k.val i ∘ e.symm) (R.smooth_partition y)
  intro k
  by_cases hk : y.val ∈ tsupport (R.ρ k)
  · obtain ⟨b,hb,he⟩ := P.transition A y hi (R.sub k hk)
    exact Or.inr (Weights.log_factor hq hw hz hb he)
  · exact Or.inl (Coordinates.pull_eventually E y.val (notMem_tsupport_iff_eventuallyEq.mp hk))

omit [NormedAddCommGroup F] [FiberBundle F V] in
include P in
theorem smooth_potential (hq : 0 < q) (y : Y) (hy : σ y = 0) {i : Y}
    (hi : y.val ∈ A.U i) :
    let e := chartAt E y.val
    ∀ᶠ z in 𝓝 (e y), ContDiffAt ℝ ∞ (R.potential i ∘ e.symm) z := by
  intro e
  obtain ⟨a,ha,he⟩ := R.factor P hq y hy hi
  filter_upwards [ha,(P.analytic_equation A hi).eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with z haz hwz hez
  exact (((hwz.pow q).restrictScalars.contDiffAt).mul haz).congr_of_eventuallyEq hez

end DivisorNeighborhoods.Gluing.Partition
