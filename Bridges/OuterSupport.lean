module

public import Bridges.Geometric

/-!
# Vanishing at the outer boundary in Lemma 4.2

A collar where the potential vanishes gives a compact subset of the
ambient open set carrying its Levi form. Cutting off the inner end then
gives compact support on the puncture even when the potential has no
limit at the divisor.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Forms Transfer Filter Set MeasureTheory Gluing
open Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {E M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] {p : X → M} {u : M → ℝ} {U Y K : Set M}

theorem levi_of_zero {x : M} (he : ∀ᶠ z in 𝓝 x, u z = 0) :
    levi E u x = 0 := by
  let e := chartAt E x
  have hx := mem_chart_source E x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have hh : localFn E u x =ᶠ[𝓝 (e x)] fun _ => (0 : ℝ) := ht.eventually he
  unfold levi
  rw [Connection.ddc_congr hh]
  apply ext₂
  intro v w
  rw [ddc_eval contDiffAt_const]
  simp

/-- The statement only uses values of u inside the puncture. -/
def OuterZero (u : M → ℝ) (U Y : Set M) : Prop :=
  ∀ y ∈ frontier U, ∀ᶠ z in 𝓝[U \ Y] y, u z = 0

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem OuterZero.zero_off (hz : OuterZero u U Y)
    (hY : IsClosed Y) (ho : IsOpen U) (hk : IsCompact (closure U)) :
    ∃ T : Set M, IsCompact T ∧ T ⊆ U ∧ ∀ x ∈ U \ Y, x ∉ T → ∀ᶠ z in 𝓝 x, u z = 0 := by
  let S := (U \ Y) ∩ {x | u x ≠ 0}
  have hs : S ⊆ U := inter_subset_left.trans sdiff_subset
  refine ⟨closure S,hk.of_isClosed_subset isClosed_closure (closure_mono hs),?_,?_⟩
  · intro x hx
    by_contra he
    have hx' : x ∈ frontier U := ⟨closure_mono hs hx,fun h => he (interior_subset h)⟩
    have hc := eventually_nhdsWithin_iff.mp (hz x hx')
    obtain ⟨y,hy,hys⟩ := (mem_closure_iff_frequently.mp hx).and_eventually hc |>.exists
    exact hy.2 (hys hy.1)
  · intro x hx hn
    filter_upwards [(ho.sdiff hY).eventually_mem hx,isClosed_closure.isOpen_compl.eventually_mem hn]
      with z hz' hn'
    exact by_contra fun he => hn' (subset_closure (show z ∈ S from ⟨hz',he⟩))

theorem OuterZero.compact (hz : OuterZero u U Y)
    (hY : IsClosed Y) (ho : IsOpen U) (hk : IsCompact (closure U)) :
    ∃ T : Set M, IsCompact T ∧ T ⊆ U ∧ ∀ x ∈ U \ Y, x ∉ T → levi E u x = 0 := by
  obtain ⟨T,hT,hsub,hoff⟩ := hz.zero_off hY ho hk
  exact ⟨T,hT,hsub,fun x hx hn => levi_of_zero (hoff x hx hn)⟩

variable {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] {σ : ∀ y, V y}

theorem Region.levi_cut [T2Space M] [LocallyCompactSpace M] (r : Region σ p K)
    (hY : IsCompact {y | σ y = 0})
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ {y | σ y = 0} ∪ range p ∧
      ∀ x, p x ∉ T → levi E u (p x) = 0) (g : ContinuousMetric F V) :
    ∀ᶠ s in atTop, ∃ S : Set X, IsCompact S ∧
      (∀ x, x ∉ S → Metric.logWeight g σ p x ≤ s + 1 → levi E u (p x) = 0) ∧
      Mass.band (Metric.logWeight g σ p) s ⊆ S := by
  obtain ⟨T,hT,hsub,hs⟩ := hl
  obtain ⟨L,hL,hi,hlu⟩ := exists_compact_between hY r.openSet subset_union_left
  have hmem : p ⁻¹' L ∈ Metric.nearZeros σ p :=
    Filter.mem_comap.mpr ⟨L,mem_nhdsSet_iff_forall.mpr (fun _ hy => mem_interior_iff_mem_nhds.mp
      (hi hy)),Subset.rfl⟩
  filter_upwards [Metric.band_approach g σ p r.closure_compact r.inside hσ _ hmem] with s hb
  let R : M → ℝ := fun y => g.metricNorm y (σ y) ^ 2
  have hr : Continuous R := (g.metricNorm_continuous.comp hσ).pow 2
  let A := (T ∪ L) ∩ R ⁻¹' Ici (Real.exp (-(s+3)))
  have ha : IsCompact A := (hT.union hL).inter_right (isClosed_Ici.preimage hr)
  have har : A ⊆ range p := by
    intro y hy
    apply (union_subset hsub hlu hy.1).resolve_left
    intro hz
    have he : Real.exp (-(s+3)) ≤ g.metricNorm y (σ y) ^ 2 := hy.2
    rw [show σ y = 0 from hz,g.metricNorm_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact (Real.exp_pos _).not_ge he
  have he (x : X) (hx : p x ∈ T ∪ L) (hψ : Metric.logWeight g σ p x ≤ s+3) : p x ∈ A := by
    refine ⟨hx,?_⟩
    change Real.exp (-(s+3)) ≤ Metric.radius g σ p x ^ 2
    rw [← Metric.exp_neg_logWeight g σ p r.nonzero x]
    exact Real.exp_le_exp.mpr (neg_le_neg hψ)
  refine ⟨p ⁻¹' A,r.embedding.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset har]; exact ha),
    fun x hx hψ => hs x (fun ht => hx (he x (Or.inl ht) (by linarith))),?_⟩
  intro x hx
  have : Metric.logWeight g σ p x - s ≤ 3 := (abs_le.mp hx).2
  exact he x (Or.inr (hb hx)) (by linarith)

end DivisorNeighborhoods.Kahler
