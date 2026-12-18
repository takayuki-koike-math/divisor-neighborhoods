module

public import Bridges.DNFSDensity

/-!
# The DNFS boundary–bulk formula

ANNS uses a closed half-space. Its face has zero real volume, so the
bulk integral is exactly the one on the strict sublevel used in v7.
The auxiliary cutoff drops out on the boundary and in the interior.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Exterior OrientedAtlasIntegral
local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m n : ℕ} [TopologicalSpace X] [ChartedSpace (Box n) X]
    {c : A → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M} {u : M → ℝ} {t : ℝ}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] {k : Background E M}

variable {R : BoundaryDomainCharts c {x | u (p x) ≤ t}} {K : Compacts X}
open ManifoldExteriorDerivative

omit [ChartedSpace (Box n) X] [TopologicalSpace M] in
theorem ae_away (hm : Marked c (u ∘ p) t R) (j : A) :
    ∀ᵐ y ∂(volume.restrict (c j).target), u (p ((c j).symm y)) ≠ t := by
  have hs := ae_restrict_mem (μ := volume) (c j).open_target.measurableSet
  cases he : R.kind j with
  | boundary i =>
    have hz : volume {y : Box n | y i = 0} = 0 :=
      Measure.pi_hyperplane (fun _ : Fin (n+1) => (volume : Measure ℝ)) i 0
    have he' : ∀ᵐ y ∂(volume : Measure (Box n)), y i ≠ 0 := by
      simpa [ae_iff] using hz
    filter_upwards [hs,ae_restrict_of_ae he'] with y hy hne
    rw [marked_value hm he hy]
    exact fun h => hne (by linarith)
  | outside =>
    filter_upwards [hs] with y hy
    have h := hm j y hy
    rw [he] at h
    exact ne_of_gt h
  | inside =>
    filter_upwards [hs] with y hy
    have h := hm j y hy
    rw [he] at h
    exact ne_of_lt h

variable [IsManifold 𝓘(ℝ,Box n) ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- Integrate a top coefficient over the strict sublevel. -/
def strictIntegral (C : OrientedCover c) (K : Compacts X) (f : X → ℝ) (t : ℝ)
    (a : A → Box n → ℂ) : ℂ :=
  OrientedAtlasIntegral.integral c volume C K
    (fun j => {y | f ((c j).symm y) < t}.indicator (a j))

omit [TopologicalSpace M] in
theorem restrict_integral (C : OrientedCover c) (hm : Marked c (u ∘ p) t R)
    (K : Compacts X) (a b : A → Box n → ℂ)
    (he : ∀ j y, y ∈ (c j).target → u (p ((c j).symm y)) ≤ t → a j y = b j y) :
    R.toRegionCharts.integral volume C K a = strictIntegral C K (u ∘ p) t b := by
  apply OrientedAtlasIntegral.integral_congr_ae
  intro j
  filter_upwards [ae_restrict_mem (c j).open_target.measurableSet,ae_away hm j] with y hy hne
  change (R.kind j).region.indicator (a j) y =
    {z | u (p ((c j).symm z)) < t}.indicator (b j) y
  have hiff : y ∈ (R.kind j).region ↔ u (p ((c j).symm y)) < t :=
    (R.mem_iff j y hy).trans (le_iff_lt_or_eq.trans (or_iff_left hne))
  by_cases h : y ∈ (R.kind j).region
  · rw [indicator_of_mem h,indicator_of_mem (show y ∈ {z | u (p ((c j).symm z)) < t}
      from hiff.mp h)]
    exact he j y hy (hiff.mp h).le
  · rw [indicator_of_notMem h,indicator_of_notMem (show y ∉ {z | u (p ((c j).symm z)) < t}
      from mt hiff.mpr h)]

omit [TopologicalSpace M] in
theorem boundary_congr (C : OrientedCover c) (hm : Marked c (u ∘ p) t R)
    (K : Compacts X) (η ζ : Section (E := Box n) (M := X) n)
    (he : ∀ x, u (p x) = t → η x = ζ x) :
    R.boundaryIntegral C K η = R.boundaryIntegral C K ζ := by
  unfold BoundaryDomainCharts.boundaryIntegral BoundaryDomainCharts.boundarySum
  let P := compactPartition c C K
  apply Finset.sum_congr rfl
  intro j _
  unfold BoundaryDomainCharts.chartBoundary
  cases hi : R.kind (P.chart j) with
  | inside | outside => rfl
  | boundary i =>
    simp only [DomainChartKind.boundaryIntegral]
    congr 1
    apply setIntegral_congr_fun
    · exact (c _).open_target.measurableSet.preimage (faceMap_smooth n i 0).continuous.measurable
    intro y hy
    have hv := marked_value hm hi (y := i.insertNth 0 y) hy
    rw [Fin.insertNth_apply_same,sub_zero] at hv
    dsimp only
    rw [coordinate_weighted,coordinate_weighted]
    unfold coordinate
    erw [he _ hv]

/-- Equation (4.3), with the unmodified form on the boundary. -/
theorem dnfs_bulk (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hk : k.IsKahler) (hu : Regular E p u) (hm : Marked c (u ∘ p) t R)
    (hs : ∀ x ∉ K, test k p u m t x = 0) :
    R.boundaryIntegral C K ((U.frames C).component n (primitive k p u m)) =
      strictIntegral C K (u ∘ p) t (topIn p c (bulk k p u m)) := by
  let L := U.frames C
  let η := L.component n (test k p u m t)
  have hd := test_derivative U C hp hk hu m t
  have hs' : ∀ x ∉ K, η x = 0 := by
    intro x hx
    unfold η PointFrames.component
    rw [hs x hx,map_zero]
    rfl
  have he : R.boundaryIntegral C K η =
      R.boundaryIntegral C K (L.component n (primitive k p u m)) := by
    apply boundary_congr C hm
    intro x hx
    unfold η PointFrames.component
    rw [test_eq k hx.le]
  rw [← he,← R.stokes C K η (L.smooth_part hd n) hs']
  apply restrict_integral C hm
  intro j y hy hx
  change extDeriv (coordinate (c j) (L.component n (test k p u m t))) y (frame n) = _
  rw [L.component_chart,← (hd j y hy).degree,← U.coefficient_eq C _ j hy]
  change part (n+1) (pull (L.tangent (c j) y) (testD k p u m t ((c j).symm y))) _ = _
  rw [testD_eq k hu hx]
  rfl

end DivisorNeighborhoods.Kahler.Boundary
