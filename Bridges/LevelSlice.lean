module

public import Bridges.CompactLevels
public import Bridges.Tangential
public import ANNS.ChapterI.SubmersionCoordinates

/-!
# Regular levels in the punctured domain

ANNS gives smooth coordinates and their smooth inverse. In these
coordinates the hypersurface is exactly the zero slice, with a single
real normal coordinate. The complex tangent condition is imposed on the
defining function in the original complex coordinates.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Φ : M → ℝ} {U : Set M} {x : M}
open Coefficients

variable [IsManifold 𝓘(ℂ,E) ∞ M] {t : ℝ}

def RegularValue (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (Φ : M → ℝ) (U : Set M) (t : ℝ) : Prop :=
  ∀ x ∈ levelSet Φ U t, diff E Φ x ≠ 0

/-- A smooth real hypersurface chart in the given open domain. -/
def SliceAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (Φ : M → ℝ) (U : Set M) (t : ℝ) (x : M) : Prop :=
  ∃ e : OpenPartialHomeomorph E (ℝ × (diff E Φ x).ker),
    chartAt E x x ∈ e.source ∧ e.source ⊆ (chartAt E x).target ∧
    e (chartAt E x x) = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ y ∈ e.source, (chartAt E x).symm y ∈ U ∧
      ((chartAt E x).symm y ∈ levelSet Φ U t ↔ (e y).1 = 0)

/-- Compactness, smooth real codimension one and vanishing of the Levi
form on the complex tangents. -/
structure CompactLeviFlatLevel (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [ChartedSpace E M] (Φ : M → ℝ) (U : Set M) (t : ℝ) : Prop where
  nonempty : (levelSet Φ U t).Nonempty
  compact : IsCompact (levelSet Φ U t)
  regular : RegularValue E Φ U t
  slice : ∀ x ∈ levelSet Φ U t, SliceAt E Φ U t x
  zero : ∀ x ∈ levelSet Φ U t, TangentialZero E Φ x

omit [FiniteDimensional ℂ E] in
theorem slice_of_regular (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ Φ U)
    (hx : x ∈ levelSet Φ U t) (hr : diff E Φ x ≠ 0) : SliceAt E Φ U t x := by
  let : IsManifold 𝓘(ℝ,E) ∞ M := Gluing.real_manifold E M
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := chartAt E x
  have hs := mem_chart_source E x
  let A := e.target ∩ e.symm ⁻¹' U
  have ha : IsOpen A := e.continuousOn_symm.isOpen_inter_preimage e.open_target ho
  have hxa : e x ∈ A := ⟨e.map_source hs,by
    change e.symm (e x) ∈ U
    rw [e.left_inv hs]
    exact hx.1⟩
  have hc : ContDiffOn ℝ ∞ (localFn E Φ x) A := by
    have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := contMDiffOn_chart_symm
    exact (hf.comp (he.mono inter_subset_left) inter_subset_right).contDiffOn
  have hsur : Function.Surjective (diff E Φ x) := by
    obtain ⟨v,hv⟩ : ∃ v, diff E Φ x v ≠ 0 := by
      by_contra! h
      exact hr (ContinuousLinearMap.ext h)
    intro r
    exact ⟨(r / diff E Φ x v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩
  obtain ⟨u,hu,hsub,hzero,hfwd,hback,hlev⟩ :=
    ANNS.SubmersionCoordinates.level_set_normalForm ha hc hxa hsur
  refine ⟨u,hu,hsub.trans inter_subset_left,hzero,hfwd,hback,?_⟩
  intro y hy
  have hy' : e.symm y ∈ U := (hsub hy).2
  refine ⟨hy',?_⟩
  have hh := hlev y
  rw [localFn_center,hx.2] at hh
  exact (and_iff_right hy').trans hh

end DivisorNeighborhoods.Kahler
