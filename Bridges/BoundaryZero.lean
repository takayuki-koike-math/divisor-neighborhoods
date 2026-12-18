module

public import Bridges.PositiveFace
public import Bridges.BoundaryAtlas

/-!
# The zero boundary integral and the face densities

Use the ANNS boundary Stokes theorem with a nonnegative smooth
partition. A point of the level is contained in a chart with positive
partition weight, so cancellation between different charts is excluded.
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

open OrientedAtlasIntegral ManifoldExteriorDerivative
local notation "Box" => ANNS.BoxFormStokes.Model

variable {n : ℕ} {X A : Type} [TopologicalSpace X] [ChartedSpace (Box n) X]
    {c : A → OpenPartialHomeomorph X (Box n)}
    {f : X → ℝ} {t : ℝ} {K : Compacts X}
    {η : Section (E := Box n) (M := X) n}
    {R : BoundaryDomainCharts c {x | f x ≤ t}}

def face (e : OpenPartialHomeomorph X (Box n))
    (η : Section (E := Box n) (M := X) n) (i : Fin (n+1)) (y : Box n) :=
  (-faceCoefficient n i (coordinate e η y)).re

theorem face_weight (e : OpenPartialHomeomorph X (Box n)) (w : X → ℝ)
    (η : Section (E := Box n) (M := X) n) (i : Fin (n+1)) (y : Box n) :
    face e (weightedSection w η) i y = w (e.symm y) * face e η i y := by
  have hw : ∀ (a : BoxFormStokes.Form n) (r : ℝ), faceCoefficient n i (r • a) =
      r • faceCoefficient n i a := fun a r => map_smul ((faceCoefficient n i).restrictScalars ℝ) r a
  rw [face,coordinate_weighted,face,hw,← smul_neg,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

variable [IsManifold 𝓘(ℝ,Box n) ∞ X] [T2Space X] [SigmaCompactSpace X]

omit [IsManifold 𝓘(ℝ,Box n) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem chart_sign (j : A) (hsub : (K : Set X) ⊆ (c j).source)
    (hs : ∀ x ∉ K, η x = 0)
    (hc : ContDiffOn ℝ ∞ (coordinate (c j) η) (c j).target)
    (hp : ∀ i, R.kind j = .boundary i → ∀ y ∈ (c j).target, y i = 0 →
      0 ≤ face (c j) η i y) :
    0 ≤ (R.chartBoundary j η).re ∧ ((R.chartBoundary j η).re = 0 →
      ∀ i, R.kind j = .boundary i → ∀ y ∈ (c j).target, y i = 0 →
        face (c j) η i y = 0) := by
  unfold BoundaryDomainCharts.chartBoundary
  cases h : R.kind j with
  | inside | outside => simp [DomainChartKind.boundaryIntegral]
  | boundary i =>
    obtain ⟨ha,hb⟩ := face_sign i (coordinate (c j) η) (c j).open_target
      (coordinateCarrier (c j) K hsub).isCompact (coordinateCarrier_subset (c j) K hsub)
      hc (fun _ => coordinate_zero_outside_carrier (c j) η K hsub hs) (hp i h)
    refine ⟨ha,?_⟩
    rintro hz _ he
    cases he
    exact hb hz

theorem stokes_zero (C : OrientedCover c)
    (hη : ∀ i, ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hs : ∀ x ∉ K, η x = 0)
    (hd : ∀ i y, y ∈ (c i).target → f ((c i).symm y) ≤ t →
      derivativeCoefficients c η i y = 0) : R.boundaryIntegral C K η = 0 := by
  rw [← R.stokes C K η hη hs,RegionCharts.integral]
  refine (OrientedAtlasIntegral.integral_congr_ae c volume C K _ 0 ?_).trans
    (OrientedAtlasIntegral.integral_zero c volume C K)
  intro i
  filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with y hy
  change (R.kind i).region.indicator (derivativeCoefficients c η i) y = 0
  by_cases hr : y ∈ (R.kind i).region
  · rw [indicator_of_mem hr]
    exact hd i y hy ((R.mem_iff i y hy).mp hr)
  · exact indicator_of_notMem hr _

theorem face_vanishes (C : OrientedCover c) (hm : Marked c f t R)
    (hη : ∀ i, ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hs : ∀ x ∉ K, η x = 0) (hK : ∀ x, f x = t → x ∈ K)
    (hp : ∀ j i, R.kind j = .boundary i → ∀ y ∈ (c j).target, y i = 0 →
      0 ≤ face (c j) η i y)
    (hz : R.boundaryIntegral C K η = 0) (x : X) (hx : f x = t) :
    ∃ j i, R.kind j = .boundary i ∧ x ∈ (c j).source ∧ c j x i = 0 ∧
      face (c j) η i (c j x) = 0 := by
  obtain ⟨P,hP⟩ := nonnegative_partition C K
  let ζ := fun j : P.Index => weightedSection (P.weight j) η
  have hpiece (j : P.Index) : 0 ≤ (R.chartBoundary (P.chart j) (ζ j)).re ∧
      ((R.chartBoundary (P.chart j) (ζ j)).re = 0 →
        ∀ i, R.kind (P.chart j) = .boundary i → ∀ y ∈ (c (P.chart j)).target, y i = 0 →
          face (c (P.chart j)) (ζ j) i y = 0) := by
    let L : Compacts X := ⟨tsupport (P.weight j),P.compact j⟩
    apply chart_sign (K := L) _ (P.subordinate j) _
      (weighted_coordinate_smooth _ (C.smooth _) (P.weight j) η (hη _))
    · intro i hi y hy hyi
      rw [face_weight]
      exact mul_nonneg (hP _ _) (hp _ i hi y hy hyi)
    · intro z hz'
      change P.weight j z • η z = 0
      rw [image_eq_zero_of_notMem_tsupport hz']
      ext v
      simp
  have hsum : (∑ j : P.Index, (R.chartBoundary (P.chart j) (ζ j)).re) = 0 := by
    rw [← Complex.re_sum]
    have he := R.boundaryIntegral_eq_partition C K P η hη hs
    rw [hz] at he
    exact congrArg Complex.re he.symm
  obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((P.sum_eq_one x (hK x hx)).trans_ne one_ne_zero)
  have hsub := P.subordinate j (subset_tsupport (P.weight j) hj')
  have htar := (c (P.chart j)).map_source hsub
  have hside := hm _ _ htar
  rw [(c _).left_inv hsub,hx] at hside
  cases he : R.kind (P.chart j) with
  | outside | inside => rw [he] at hside; exact (lt_irrefl t hside).elim
  | boundary i =>
    rw [he] at hside
    have hyi : (c (P.chart j)) x i = 0 := hside.trans (sub_self t)
    have hw := (hpiece j).2 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => (hpiece k).1)).mp hsum j hj) i he _ htar hyi
    unfold ζ at hw
    rw [face_weight,(c _).left_inv hsub] at hw
    exact ⟨_,i,he,hsub,hyi,(mul_eq_zero.mp hw).resolve_left hj'⟩

end DivisorNeighborhoods.Kahler.Boundary
