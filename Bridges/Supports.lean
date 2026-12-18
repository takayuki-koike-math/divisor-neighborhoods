module

public import Bridges.Operations

/-!
# The two compact supports on U ∖ Y

A closed norm sublevel avoiding zero cuts off the inner end. An upper
bound on the outer compact set is used only to choose the threshold.
Neither u nor the logarithmic weight is required to have compact support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {p : X → M}
variable {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {g : ContinuousMetric F V} {K : Set M} {Φ : M → ℝ}
    {c₀ : ℝ}


theorem SmoothAt.continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {z : M} (h : SmoothAt E Φ z) : ContinuousAt Φ z := by
  have hc : ContinuousAt (localFn E Φ z) (chartAt E z z) := ContDiffAt.continuousAt h
  apply (hc.comp (x := z) ((chartAt E z).continuousAt (mem_chart_source E z))).congr_of_eventuallyEq
  filter_upwards [(chartAt E z).open_source.eventually_mem (mem_chart_source E z)] with t ht
  simp [localFn,(chartAt E z).left_inv ht]

/-- p identifies X with the puncture of an open neighborhood of the zero
set, with compact closure contained in K. -/
structure Region (σ : ∀ y, V y) (p : X → M) (K : Set M) : Prop where
  embedding : Topology.IsEmbedding p
  nonzero : ∀ x, σ (p x) ≠ 0
  openSet : IsOpen ({y | σ y = 0} ∪ range p)
  closure_compact : IsCompact K
  inside : ∀ x, p x ∈ K

def OuterBound (σ : ∀ y, V y) (p : X → M) (K : Set M) (Φ : M → ℝ) (c₀ : ℝ) : Prop :=
  ∀ y ∈ K, σ y ≠ 0 → c₀ ≤ Φ y → y ∈ range p

namespace Region
variable (r : Region σ p K)

omit [∀ y, NormedSpace ℂ (V y)] in
include r in
theorem threshold (hΦ : ContinuousOn Φ (K \ {y | σ y = 0})) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ OuterBound σ p K Φ c₀ := by
  have hc := r.closure_compact.diff r.openSet
  obtain ⟨B,hB⟩ := hc.bddAbove_image (hΦ.mono (sdiff_subset_sdiff_right subset_union_left))
  refine ⟨max B 0 + 1, by linarith [le_max_right B (0 : ℝ)], ?_⟩
  intro y hy hn he
  by_contra h
  have hle : Φ y ≤ B := hB ⟨y,⟨hy,fun hm => hm.elim hn h⟩,rfl⟩
  linarith [le_max_left B (0 : ℝ)]

include r in
theorem compact_cut [T2Space M]
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ContinuousOn Φ (K \ {y | σ y = 0})) (ho : OuterBound σ p K Φ c₀)
    (g : ContinuousMetric F V) (s : ℝ) :
    ∃ S : Set X, IsCompact S ∧ ∀ x, c₀ ≤ Φ (p x) → Metric.logWeight g σ p x ≤ s → x ∈ S := by
  let R : M → ℝ := fun y => g.metricNorm y (σ y) ^ 2
  have hr : Continuous R := (g.metricNorm_continuous.comp hσ).pow 2
  let L := K ∩ R ⁻¹' Ici (Real.exp (-s))
  have hl : IsCompact L := r.closure_compact.inter_right (isClosed_Ici.preimage hr)
  have hn (y : M) (hy : y ∈ L) : σ y ≠ 0 := by
    intro hz
    have he : Real.exp (-s) ≤ g.metricNorm y (σ y) ^ 2 := hy.2
    rw [hz,g.metricNorm_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact (Real.exp_pos _).not_ge he
  have hc : ContinuousOn Φ L := hΦ.mono fun y hy => ⟨hy.1, hn y hy⟩
  let T := L ∩ Φ ⁻¹' Ici c₀
  have ht : IsCompact T := hl.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hl.isClosed isClosed_Ici) inter_subset_left
  have hsub : T ⊆ range p := fun y hy => ho y hy.1.1 (hn y hy.1) hy.2
  refine ⟨p ⁻¹' T,r.embedding.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset hsub]; exact ht),
    fun x hx hψ => ⟨⟨r.inside x, ?_⟩, hx⟩⟩
  change Real.exp (-s) ≤ Metric.radius g σ p x ^ 2
  rw [← Metric.exp_neg_logWeight g σ p r.nonzero x]
  exact Real.exp_le_exp.mpr (neg_le_neg hψ)

include r in
/-- One compact set contains the nonzero parts of both products. -/
theorem common_cut [T2Space M] (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : ContinuousOn Φ (K \ {y | σ y = 0})) (ho : OuterBound σ p K Φ c₀)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (g : ContinuousMetric F V) :
    ∀ᶠ s in atTop, ∃ S : Set X, IsCompact S ∧
      (∀ x, c₀ ≤ Φ (p x) → Metric.logWeight g σ p x ≤ s+1 → x ∈ S) ∧
      Mass.band (Metric.logWeight g σ p) s ⊆ S := by
  have he := Metric.band_approach g σ p r.closure_compact r.inside hσ _
    (ht.eventually (eventually_ge_atTop c₀))
  filter_upwards [he] with s hs
  obtain ⟨S,hS,hh⟩ := r.compact_cut hσ hΦ ho g (s+3)
  refine ⟨S,hS,fun x hx hu => hh x hx (by linarith),fun x hx => hh x (hs hx) ?_⟩
  have h : Metric.logWeight g σ p x - s ≤ 3 := (abs_le.mp hx).2
  linarith

end Region
end DivisorNeighborhoods.Kahler
