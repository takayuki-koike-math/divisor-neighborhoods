module

public import Bridges.ChartVolume

/-!
# The ambient measure of Theorem 1.1

The relatively compact real charts have finite local measures. The
overlap identity for these measures suffices to glue them on X using
a countable subcover. No finiteness of the total mass on X is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Ambient
open Set Filter Kahler MeasureTheory
open ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

local notation "Box" => ANNS.BoxFormStokes.Model

open Kahler.PositiveDensity

variable {r : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] [SecondCountableTopology X] [ChartedSpace (Box r) X]
    {c : X → OpenPartialHomeomorph X (Box r)} {v : X → Box r → ℂ}

/-- Glue the local densities on X, retaining their full chart test laws. -/
theorem measure (C : OrientedCover c) (hc : ∀ x, x ∈ (c x).source)
    (h : PositiveDensity c volume v) :
    ∃ μ : Measure X, IsFiniteMeasureOnCompacts μ ∧ μ.IsOpenPosMeasure ∧ VolumeCharts c volume μ v := by
  classical
  obtain ⟨S,hS,hcov⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (c x).open_source.mem_nhds (hc x))
  have hne : S.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hcov.symm ▸ (mem_univ x))
    exact ⟨i,hi⟩
  obtain ⟨f,rfl⟩ := hS.exists_eq_range hne
  let U (j : ℕ) := (c (f j)).source
  have hU (j : ℕ) : MeasurableSet (U j) := (c (f j)).open_source.measurableSet
  let D := disjointed U
  have hD (j : ℕ) : MeasurableSet (D j) := MeasurableSet.disjointed hU j
  have hu : ⋃ j, D j = univ := by
    rw [iUnion_disjointed]
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,⟨j,rfl⟩,hx⟩ := mem_iUnion₂.mp (hcov.symm ▸ (mem_univ x))
    exact mem_iUnion.mpr ⟨j,hx⟩
  let m := localMeasure c volume v
  let μ := Measure.sum fun j => (m (f j)).restrict (D j)
  have hm : Matches c volume v μ := by
    intro i s hs hi
    have hd : Pairwise (Function.onFun Disjoint (fun j => s ∩ D j)) :=
      fun j k hj => (disjoint_disjointed U hj).mono inter_subset_right inter_subset_right
    have he : m i s = ∑' j, m i (s ∩ D j) := by
      rw [← measure_iUnion hd (fun j => hs.inter (hD j)),← inter_iUnion,hu,inter_univ]
    rw [he,Measure.sum_apply _ hs]
    apply tsum_congr
    intro j
    rw [Measure.restrict_apply hs]
    exact h.overlap C (f j) i _ (hs.inter (hD j))
      (inter_subset_right.trans (disjointed_subset U j)) (inter_subset_left.trans hi)
  have : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    refine ⟨(c x).source,(c x).open_source.mem_nhds (hc x),?_⟩
    rw [hm x _ (c x).open_source.measurableSet Subset.rfl]
    have := h.finite x
    exact measure_lt_top _ _
  exact ⟨μ,inferInstance,h.open_pos C hm,h.chart_test hm⟩

end DivisorNeighborhoods.Trace.Ambient
