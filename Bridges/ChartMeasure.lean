module

public import Bridges.Functional

/-!
# From local volume coordinates to the ANNS integral

Test against continuous functions supported inside a single chart.
The finite smooth partition chosen by ANNS gives the global comparison
on every compact set, independently of the form degree and cutoff.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS.OrientedAtlasIntegral MeasureTheory TopologicalSpace Set
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {c : A → OpenPartialHomeomorph X E} {μ : Measure E}
    {ν : Measure X} [IsFiniteMeasure ν] {v : A → E → ℂ}

/-- Local expression of the measure in the coordinates of the cover. -/
def VolumeCharts (c : A → OpenPartialHomeomorph X E) (μ : Measure E)
    (ν : Measure X) (v : A → E → ℂ) : Prop :=
  ∀ (i : A) (u : X → ℂ), Continuous u → HasCompactSupport u → tsupport u ⊆ (c i).source →
    (∫ x, u x ∂ν) = ∫ y in (c i).target, u ((c i).symm y) * v i y ∂μ

omit [IsFiniteMeasure ν] in
theorem VolumeCharts.compute [IsFiniteMeasureOnCompacts ν] (h : VolumeCharts c μ ν v) (C : OrientedCover c)
    (K : Compacts X) (f : A → E → ℂ) (u : X → ℂ)
    (hu : Continuous u) (hs : ∀ x ∉ K, u x = 0)
    (he : ∀ i y, y ∈ (c i).target → f i y = u ((c i).symm y) * v i y) :
    (∫ x, u x ∂ν) = ANNS.OrientedAtlasIntegral.integral c μ C K f := by
  let P := compactPartition c C K
  let g : P.Index → X → ℂ := fun j => (P.weight j : X → ℝ) • u
  have hc (j : P.Index) : Continuous (g j) := (P.weight j).property.continuous.smul hu
  have hk (j : P.Index) : HasCompactSupport (g j) := (P.compact j).smul_right
  have ht (j : P.Index) : tsupport (g j) ⊆ (c (P.chart j)).source :=
    (tsupport_smul_subset_left _ _).trans (P.subordinate j)
  have hi (j : P.Index) : Integrable (g j) ν := (hc j).integrable_of_hasCompactSupport (hk j)
  have hh : (fun x => ∑ j, g j x) = u := by
    funext x
    change (∑ j, P.weight j x • u x) = _
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ K
    · rw [P.sum_eq_one _ hx,one_smul]
    · rw [hs _ hx,smul_zero]
  calc
    _ = ∑ j, ∫ x, g j x ∂ν := by
      rw [← integral_finsetSum _ (fun j _ => hi j)]
      exact congrArg (fun w : X → ℂ => ∫ x, w x ∂ν) hh.symm
    _ = _ := by
      change _ = ∑ j : P.Index, ∫ y in (c (P.chart j)).target,
        P.weight j ((c (P.chart j)).symm y) • f (P.chart j) y ∂μ
      apply Finset.sum_congr rfl
      intro j _
      rw [h (P.chart j) _ (hc j) (hk j) (ht j)]
      apply setIntegral_congr_fun (c (P.chart j)).open_target.measurableSet
      intro y hy
      dsimp only
      rw [he _ _ hy,← smul_mul_assoc]
      rfl

theorem VolumeCharts.compare (h : VolumeCharts c μ ν v) (C : OrientedCover c)
    (K : Compacts X) (f : A → E → ℂ) (u : X → ℂ)
    (hu : Continuous u) (hs : ∀ x ∉ K, u x = 0)
    (he : ∀ i y, y ∈ (c i).target → f i y = u ((c i).symm y) * v i y) :
    (∫ x, (u x).re ∂ν) = (ANNS.OrientedAtlasIntegral.integral c μ C K f).re := by
  have hsu : HasCompactSupport u :=
    K.isCompact.of_isClosed_subset (isClosed_tsupport u)
      (closure_minimal (fun x hx => by_contra fun hn => hx (hs x hn)) K.isCompact.isClosed)
  exact (integral_re (hu.integrable_of_hasCompactSupport hsu)).trans
    (congrArg Complex.re (h.compute C K f u hu hs he))

end DivisorNeighborhoods.Kahler

