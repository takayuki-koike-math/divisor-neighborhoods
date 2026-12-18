module

public import Bridges.PrimitiveV7Factor

/-!
# Single-valued germs of the connection on a neighborhood of the divisor

Choose a potential at each point where some partition function is active.
Only the antiholomorphic differential of each fixed function is used. No
derivative of the rule selecting an index occurs.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gluing.Partition
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open Connection
variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W}
    {m q : ℕ} {D : Jet.DivisorData (E := E) Y m} {A : Assembly.Adapted L D q}
    (R : Partition A)

/-- A point-dependent choice of a function on the original manifold. -/
def selected (x : M) : M → ℂ := by
  classical
  exact if h : ∃ k : ↥A.active, x ∈ tsupport (R.ρ k) then R.potential h.choose.val else 0

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem transition_one (hq : 0 < q) (y : Y) {i j : Y} (hi : y.val ∈ A.U i)
    (hj : y.val ∈ A.U j) :
    let e := chartAt E y.val
    AnalyticAt ℂ (Patching.t A j i ∘ e.symm) (e y) ∧
      (Patching.t A j i ∘ e.symm) (e y) = 1 := by
  intro e
  have hm := ((A.isOpen j).inter (A.isOpen i)).mem_nhds
    (show y.val ∈ A.U j ∩ A.U i from ⟨hj,hi⟩)
  refine ⟨Coordinates.analytic_pull ((Patching.t_hol A j i).contMDiffAt hm),?_⟩
  rw [Function.comp_apply,e.left_inv (mem_chart_source E y.val)]
  exact Patching.t_center A hq y hj hi

theorem agreement (hq : 0 < q) (y : Y) {i j : Y} (hi : y.val ∈ A.U i)
    (hj : y.val ∈ A.U j)
    (hf : ContDiffAt ℝ ∞ (R.potential i ∘ (chartAt E y.val).symm) (chartAt E y.val y)) :
    let e := chartAt E y.val
    eta (R.potential j ∘ e.symm) =ᶠ[𝓝 (e y)] eta (R.potential i ∘ e.symm) ∧
      etaBar (R.potential j ∘ e.symm) =ᶠ[𝓝 (e y)] etaBar (R.potential i ∘ e.symm) ∧
      theta (R.potential j ∘ e.symm) =ᶠ[𝓝 (e y)] theta (R.potential i ∘ e.symm) := by
  intro e
  obtain ⟨ht,h₁⟩ := transition_one (A := A) hq y hj hi
  refine potential_glue (p := e y) (fun k => R.ρ k ∘ e.symm)
    (fun k => Patching.t A k.val i ∘ e.symm) (fun k => Patching.t A k.val j ∘ e.symm)
    (Patching.t A i j ∘ e.symm) ht h₁ (Coordinates.pull_eventually E y.val (R.one y y.property))
    ?_ hf
  intro k
  by_cases hk : y.val ∈ tsupport (R.ρ k)
  · have hk' := R.sub k hk
    obtain ⟨ha,hb⟩ := transition_one (A := A) hq y hi hk'
    refine Or.inr ⟨ha,hb,?_⟩
    filter_upwards [Coordinates.pull_eventually E y.val ((A.isOpen i).eventually_mem hi),
      Coordinates.pull_eventually E y.val ((A.isOpen j).eventually_mem hj),
      Coordinates.pull_eventually E y.val ((A.isOpen k.val).eventually_mem hk')] with z hi' hj' hk''
    exact (Patching.t_law A hk'' hi' hj').symm
  · exact Or.inl (Coordinates.pull_eventually E y.val (notMem_tsupport_iff_eventuallyEq.mp hk))

variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [FiberBundle F V]
    {h : ContinuousMetric F V} {σ : ∀ y, V y} (P : Presentation D L h σ)


omit [NormedAddCommGroup F] [FiberBundle F V] in
include P in
theorem select_near (hq : 0 < q) (y : Y) (hy : σ y = 0) {i : Y} (hi : y.val ∈ A.U i) :
    let e := chartAt E y.val
    ∀ᶠ z in 𝓝 (e y),
      ContDiffAt ℝ ∞ (R.selected (e.symm z) ∘ e.symm) z ∧
      eta (R.selected (e.symm z) ∘ e.symm) z = eta (R.potential i ∘ e.symm) z ∧
      etaBar (R.selected (e.symm z) ∘ e.symm) z = etaBar (R.potential i ∘ e.symm) z := by
  classical
  intro e
  have hf := (R.smooth_potential P hq y hy hi).self_of_nhds
  have hall (k : ↥A.active) : ∀ᶠ z in 𝓝 (e y), e.symm z ∈ tsupport (R.ρ k) →
      ContDiffAt ℝ ∞ (R.potential k.val ∘ e.symm) z ∧
      eta (R.potential k.val ∘ e.symm) z = eta (R.potential i ∘ e.symm) z ∧
      etaBar (R.potential k.val ∘ e.symm) z = etaBar (R.potential i ∘ e.symm) z := by
    by_cases hk : y.val ∈ tsupport (R.ρ k)
    · have hk' := R.sub k hk
      obtain ⟨ha,hb,_⟩ := R.agreement hq y hi hk' hf
      filter_upwards [R.smooth_potential P hq y hy hk',ha,hb] with z hs hau hbu
      exact fun _ => ⟨hs,hau,hbu⟩
    · filter_upwards [Coordinates.pull_eventually E y.val
        ((isClosed_tsupport (R.ρ k)).isOpen_compl.eventually_mem hk)] with z hz
      exact fun h' => (hz h').elim
  filter_upwards [eventually_all.mpr hall,Coordinates.pull_eventually E y.val
    (R.one y y.property)] with z h' hs
  have he : ∃ k : ↥A.active, e.symm z ∈ tsupport (R.ρ k) := by
    by_contra! hn
    have hh := Finset.sum_eq_zero (s := Finset.univ) (f := fun k => R.ρ k (e.symm z))
      (fun k _ => (notMem_tsupport_iff_eventuallyEq.mp (hn k)).self_of_nhds)
    exact zero_ne_one (hh.symm.trans hs)
  rw [selected,dite_eq_left he]
  exact h' he.choose he.choose_spec

end DivisorNeighborhoods.Gluing.Partition
