module

public import Bridges.BandGrowth
public import Bridges.BandConstruction

/-!
# The threshold in the construction of LocalForms

Compactness of the band suffices at an individual level. This separates
a threshold depending only on the logarithmic norm from the compact
set supporting the Levi form of the variable function.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Region
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler Forms Transfer Coefficients MeasureTheory Set Filter
open Bundle ANNS.HermitianMetric ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral
open scoped Manifold ContDiff Topology ENNReal Matrix ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 260000

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {p : X → M} {K : Set M}

/-- Compactness after both imposing a compact base set and bounding the log norm. -/
theorem compact_below (r : Region σ p K)
    (hσ : Continuous (fun x => (⟨x,σ x⟩ : TotalSpace F V)))
    (g : ContinuousMetric F V) {T : Set M} (hT : IsCompact T)
    (ht : T ⊆ {y | σ y = 0} ∪ range p) (s : ℝ) :
    ∃ S : Set X, IsCompact S ∧ ∀ x, p x ∈ T → Metric.logWeight g σ p x ≤ s → x ∈ S := by
  let R : M → ℝ := fun y => g.metricNorm y (σ y) ^ 2
  have hr : Continuous R := (g.metricNorm_continuous.comp hσ).pow 2
  let A := T ∩ R ⁻¹' Ici (Real.exp (-s))
  have ha : IsCompact A := hT.inter_right (isClosed_Ici.preimage hr)
  have har : A ⊆ range p := by
    intro y hy
    apply (ht hy.1).resolve_left
    intro hz
    have hu : Real.exp (-s) ≤ g.metricNorm y (σ y) ^ 2 := hy.2
    rw [show σ y = 0 from hz,g.metricNorm_zero,zero_pow (by decide : 2 ≠ 0)] at hu
    exact (Real.exp_pos _).not_ge hu
  have hm : IsCompact (p ⁻¹' A) := r.embedding.isCompact_iff.mpr
    (by rw [image_preimage_eq_of_subset har]; exact ha)
  refine ⟨_,hm,?_⟩
  intro x hx hs
  refine ⟨hx,?_⟩
  change Real.exp (-s) ≤ Metric.radius g σ p x ^ 2
  rw [← Metric.exp_neg_logWeight g σ p r.nonzero x]
  exact Real.exp_le_exp.mpr (neg_le_neg hs)

/-- High bands are compact even if there is no proper exhaustion on the base. -/
theorem compact_tail [T2Space M] [LocallyCompactSpace M] (r : Region σ p K)
    (hY : IsCompact {y | σ y = 0}) (hσ : Continuous (fun x => (⟨x,σ x⟩ : TotalSpace F V)))
    (g : ContinuousMetric F V) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ≥ b, IsCompact (Mass.band (Metric.logWeight g σ p) s) := by
  obtain ⟨T,hT,hi,hsub⟩ := exists_compact_between hY r.openSet subset_union_left
  have hmem : p ⁻¹' T ∈ Metric.nearZeros σ p :=
    Filter.mem_comap.mpr ⟨T,mem_nhdsSet_iff_forall.mpr (fun _ hy => mem_interior_iff_mem_nhds.mp
      (hi hy)),Subset.rfl⟩
  have he := Metric.band_approach g σ p r.closure_compact r.inside hσ _ hmem
  have hc := Metric.continuous_logWeight g σ p hσ r.embedding.continuous r.nonzero
  obtain ⟨b,hb⟩ := eventually_atTop.1 he
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro s hs
  obtain ⟨S,hS,hbelow⟩ := r.compact_below hσ g hT hsub (s+3)
  apply hS.of_isClosed_subset (isClosed_le (hc.sub continuous_const).abs continuous_const)
  intro x hx
  have h : Metric.logWeight g σ p x - s ≤ 3 := (abs_le.mp hx).2
  exact hbelow x (hb s ((le_max_right _ _).trans hs) hx) (by linarith)

/-- The set on which both factors may contribute is compact for every
admissible function once the band itself is compact. -/
theorem trim (r : Region σ p K)
    (hσ : Continuous (fun x => (⟨x,σ x⟩ : TotalSpace F V)))
    (g : ContinuousMetric F V) {T : Set M} (hT : IsCompact T)
    (ht : T ⊆ {y | σ y = 0} ∪ range p) {s : ℝ}
    (hb : IsCompact (Mass.band (Metric.logWeight g σ p) s)) :
    ∃ S : Set X, IsCompact S ∧
      (∀ x, x ∉ S → Metric.logWeight g σ p x ≤ s + 1 → p x ∉ T) ∧
      Mass.band (Metric.logWeight g σ p) s ⊆ S := by
  obtain ⟨S,hS,hbelow⟩ := r.compact_below hσ g hT ht (s+1)
  refine ⟨_,hS.union hb,?_,subset_union_right⟩
  exact fun x hx hu hxt => hx (Or.inl (hbelow x hxt hu))

end DivisorNeighborhoods.Kahler.Region
