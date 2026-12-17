module

public import Bridges.Coefficients
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform coordinate bounds for the two unitary frames in §4

The length of a vector in the chart may vary with the base point.
Compactness of the coordinate unit sphere gives a single bound for all
metric unit vectors on a neighborhood of the center. Neither diagonalizing
frame needs to vary continuously with the base point.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DivisorNeighborhoods.Coefficients

/-- Local metric lengths in a fixed chart. Joint continuity and positivity
are needed only over the center and only on the coordinate unit sphere.
Positive homogeneity is used on a neighborhood of the center. -/
structure Length (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] (y : M) where
  size : M → E → ℝ
  continuous : ∀ v : E, ‖v‖ = 1 →
    ContinuousAt (fun p : M × E => size p.1 p.2) (y, v)
  positive : ∀ v : E, ‖v‖ = 1 → 0 < size y v
  homogeneous : ∀ᶠ z in 𝓝 y, ∀ (v : E) (c : ℝ), 0 < c → size z (c • v) = c * size z v

namespace Length

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] {y : M}

/-- The positive lower bound persists in all directions at once.
The compactness argument also covers a zero-dimensional model. -/
theorem lower [FiniteDimensional ℝ E] (l : Length E y) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ z in 𝓝 y, ∀ v : E, ‖v‖ = 1 → d ≤ l.size z v := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hk := isCompact_sphere (0 : E) 1
  have hs {v : E} : v ∈ Metric.sphere (0 : E) 1 ↔ ‖v‖ = 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
  have hc : ContinuousOn (l.size y) (Metric.sphere (0 : E) 1) := by
    intro v hv
    exact ((l.continuous v (hs.mp hv)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨a, ha, h⟩ := hk.exists_forall_le' hc (fun v hv => l.positive v (hs.mp hv))
  obtain ⟨d, hd, hda⟩ := exists_between ha
  have hu : ∀ᶠ z in 𝓝 y, ∀ v ∈ Metric.sphere (0 : E) 1, d < l.size z v := by
    apply hk.eventually_forall_of_forall_eventually
    intro v hv
    exact (l.continuous v (hs.mp hv)).eventually (lt_mem_nhds (hda.trans_le (h v hv)))
  exact ⟨d, hd, hu.mono fun _ hz v hv => (hz v (hs.mpr hv)).le⟩

/-- One coordinate bound works for all vectors of metric length at most
one and all sufficiently close base points. -/
theorem bound [FiniteDimensional ℝ E] (l : Length E y) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ z in 𝓝 y, ∀ v : E, l.size z v ≤ 1 → ‖v‖ ≤ r := by
  obtain ⟨d, hd, hu⟩ := l.lower
  refine ⟨1 / d, by positivity, ?_⟩
  filter_upwards [hu, l.homogeneous] with z hz hhom
  intro v hv
  by_cases h : v = 0
  · rw [h, norm_zero]
    positivity
  have hn := norm_pos_iff.mpr h
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hlow := hz _ hunit
  rw [hhom _ _ (inv_pos.mpr hn), le_inv_mul_iff₀ hn] at hlow
  exact (le_div_iff₀ hd).mpr (hlow.trans hv)

end Length

open Forms Transfer

variable {R : Type*} [Ring R] {X : Type*} [MeasurableSpace X]
    {D : Calculus R} {I : Integration D} {ν : Measure X}
    {u ψ : X → ℝ} {χ : ℝ → ℝ} {s r : ℝ}
    {v : Volume I ν u} {q : Level v ψ χ s}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : X}

/-- The identities for both frames in `Axes` with the vectors measured in
the given metric. The coordinate norm of a frame vector is unrestricted. -/
structure UnitAxes (q : Level v ψ χ s) (x : X) (H : ι → ℝ)
    (θ : E [⋀^Fin 2]→L[ℝ] ℂ) (g : E →L[ℝ] ℝ) (size : E → ℝ) where
  h : ι → E
  t : ι → E
  bound_h : ∀ i, size (h i) ≤ 1
  bound_t : ∀ i, size (t i) ≤ 1
  radial_eq : radial q x = wFactor ι * pair H (gradEntry g ∘ h)
  trace_eq : trace q x = zFactor ι * ∑ i, H i
  mixed_eq : mixed q x = wFactor ι * pair H (thetaEntry θ ∘ h)
  gc_eq : gradientCurvature q x =
    wFactor ι * pair (thetaEntry θ ∘ t) (gradEntry g ∘ t)
  square_eq : curvatureSquare q x =
    wFactor ι * pair (thetaEntry θ ∘ t) (thetaEntry θ ∘ t)
  g_eq : gradientTrace q x = zFactor ι * ∑ i, gradEntry g (t i)
  t_eq : curvatureTrace q x = zFactor ι * ∑ i, thetaEntry θ (t i)

variable {H : ι → ℝ} {θ : E [⋀^Fin 2]→L[ℝ] ℂ} {g : E →L[ℝ] ℝ} {size : E → ℝ}

/-- Convert both frames using the same uniform comparison at the point. -/
def UnitAxes.axes (a : UnitAxes q x H θ g size)
    (hr : ∀ v, size v ≤ 1 → ‖v‖ ≤ r) : Axes q x H θ g r where
  h := a.h
  t := a.t
  bound_h i := hr _ (a.bound_h i)
  bound_t i := hr _ (a.bound_t i)
  radial_eq := a.radial_eq
  trace_eq := a.trace_eq
  mixed_eq := a.mixed_eq
  gc_eq := a.gc_eq
  square_eq := a.square_eq
  g_eq := a.g_eq
  t_eq := a.t_eq

end DivisorNeighborhoods.Coefficients
