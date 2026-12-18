module

public import Bridges.BandExpressions
public import Bridges.SmallMetric

/-!
# From chart values to the band estimates

A bound for the first derivative and curvature is sufficient in one
chart at each point of the band. The chart may depend on the point
and on the band. No derivative bound on the psh function is used.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Forms Transfer Coefficients MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal


variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    {p : X → M} {k : Background (H n) M} {u f : M → ℝ} {μ : ℝ} {χ : ℝ → ℝ}

/-- The two derivative estimates of (4.11) in charts, tested on complex lines. -/
def bandBounds (k : Background (H n) M) (p : X → M) (f : M → ℝ) (μ : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ x ∈ Mass.band (f ∘ p) s,
    ∃ y : M, p x ∈ (chartAt (H n) y).source ∧
      ∀ v : H n, (k.length y).size (p x) v ≤ 1 →
        |thetaEntry (Connection.ddc (localFn (H n) f y) (chartAt (H n) y (p x))) v| ≤
          B * Real.exp (-μ * s) ∧
        |gradEntry (fderiv ℝ (localFn (H n) f y) (chartAt (H n) y (p x))) v| ≤ B * Real.exp s

def matrixField (k : Background (H n) M) (p : X → M) (x : X) :=
  covariant (k.coeff (p x) (p x))

theorem bandBounds_of_operator
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ x ∈ Mass.band (f ∘ p) s,
      operatorBounds k f (p x) (p x) (B * Real.exp s) (B * Real.exp (-μ * s))) :
    bandBounds k p f μ := by
  obtain ⟨B,hB,he⟩ := hb
  refine ⟨B,hB,?_⟩
  filter_upwards [he] with s hs
  intro x hx
  obtain ⟨hg,ht⟩ := hs x hx
  exact ⟨p x,mem_chart_source _ _,fun v hv => ⟨unit_curvature ht hv,unit_gradient hg hv⟩⟩

variable [MeasurableSpace X] {ν : Measure X} {R : Type} [Ring R] {D : Calculus R}
    {I : Integration D} {w : Volume I ν (u ∘ p)}

theorem bands_of_charts {Hess : X → Fin n → ℝ}
    (hH : ∀ x i, 0 ≤ Hess x i) (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    (hμ : 0 ≤ μ) (hb : bandBounds k p f μ)
    (hr : ∀ᶠ s in atTop, ∃ q : Level w (f ∘ p) χ s, ChartValues q k Hess) :
    MatrixBands ν (u ∘ p) (f ∘ p) χ μ (matrixField k p)
      (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  obtain ⟨C,hC,hband⟩ := hb
  obtain ⟨L,h⟩ := cutoff_bounds hχ hc
  refine ⟨B (L * frameConstant (Fin n)) C, B_nonneg (mul_nonneg (zero_le_one.trans h.one_le)
    (zero_le_one.trans (one_le_frameConstant _))) hC,?_⟩
  filter_upwards [hr,hband,eventually_ge_atTop 0] with s hs hb' hs'
  obtain ⟨q,e⟩ := hs
  refine expressions_of_level hχ e.eval
    (e.eval.bounds_of_frames h hC hμ hs' hH e.bulk ?_) e.matrices
  intro x hx
  obtain ⟨y,hy,hv⟩ := hb' x hx
  obtain ⟨ax⟩ := e.axes x y hy
  exact ⟨_,_,mul_nonneg hC (Real.exp_pos _).le,mul_nonneg hC (Real.exp_pos _).le,
    le_rfl,le_rfl,⟨frame_of_units ax hv⟩⟩

end DivisorNeighborhoods.Lecture
