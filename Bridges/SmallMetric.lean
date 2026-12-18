module

public import Bridges.Geometric

/-!
# From (4.5) to the estimates on moving bands

Separate the input of Lemma 4.2 from the construction in Lemma 4.1.
The Kähler norms in (4.5) have their usual operator meaning on all
unit vectors. No estimates on exterior products occur in this input.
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


/-- Two elementary scalar comparisons on the band of width three. -/
theorem powers_on_band (μ : ℕ) {r t s a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hl : a * r ^ 2 ≤ Real.exp (-t)) (hu : Real.exp (-t) ≤ B * r ^ 2)
    (ht : |t - s| ≤ 3) :
    (r ^ 2)⁻¹ ≤ B * Real.exp 3 * Real.exp s ∧
    r ^ (2 * μ) ≤ (a⁻¹ * Real.exp 3) ^ μ * Real.exp (-(μ : ℝ) * s) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  constructor
  · have hd : Real.exp (-t) / B ≤ r ^ 2 := (div_le_iff₀ hB).mpr (by rwa [mul_comm])
    refine (inv_anti₀ (by positivity) hd).trans ?_
    rw [inv_div,div_eq_mul_inv,← Real.exp_neg,neg_neg,mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB.le
  · have hd : r ^ 2 ≤ a⁻¹ * Real.exp (-t) := (le_inv_mul_iff₀ ha).mpr hl
    rw [neg_mul,← mul_neg,Real.exp_natCast_mul,pow_mul,← mul_pow]
    refine pow_le_pow_left₀ (sq_nonneg _) (hd.trans ?_) _
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

variable {E M X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [Fintype ι] [DecidableEq ι] {k : Background E M}

theorem size_I (k : Background E M) (y z : M) (v : E) :
    (k.length y).size z (Complex.I • v) = (k.length y).size z v := by
  change Real.sqrt (thetaEntry (k.coeff y z) (Complex.I • v)) =
    Real.sqrt (thetaEntry (k.coeff y z) v)
  rw [thetaEntry,thetaEntry,smul_smul,Complex.I_mul_I,neg_one_smul,
    flip _ (-v) _,neg_left,neg_neg]

section Entry
variable {θ : Piece E 2} {d : E →L[ℝ] ℝ} {y z : M} {B : ℝ}

theorem unit_curvature (h : ∀ v : Fin 2 → E, (∀ j, (k.length y).size z (v j) ≤ 1) →
    ‖θ v‖ ≤ B) {v : E} (hv : (k.length y).size z v ≤ 1) :
    |thetaEntry θ v| ≤ B := by
  apply (Complex.abs_re_le_norm _).trans
  apply h
  intro j
  fin_cases j <;> simp [size_I,hv]

theorem unit_gradient (h : ∀ v : E, (k.length y).size z v ≤ 1 → ‖d v‖ ^ 2 ≤ B)
    {v : E} (hv : (k.length y).size z v ≤ 1) : |gradEntry d v| ≤ B := by
  have ha := h v hv
  have hb := h (Complex.I • v) (by rwa [size_I])
  rw [Real.norm_eq_abs,sq_abs] at ha hb
  rw [abs_of_nonneg (gradEntry_nonneg d v),gradEntry,div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ B := (sq_nonneg _).trans ha
  exact (add_le_add ha hb).trans (by nlinarith [Real.pi_gt_three])

end Entry

variable {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)] {σ : ∀ y, V y} {p : X → M}
    {h g : ContinuousMetric F V} {K : Set M} {μ : ℕ}

/-- The differential inequalities of (4.5) in any available chart.
The comparison of the two radii follows from ANNS compact comparison. -/
def SmallMetric (k : Background E M) (g h : ContinuousMetric F V) (σ : ∀ y, V y)
    (p : X → M) (μ : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in Metric.nearZeros σ p,
    ∃ y : {y | σ y = 0}, p x ∈ (chartAt E y.val).source ∧
      (∀ v : E, (k.length y).size (p x) v ≤ 1 →
        ‖G E g σ y (p x) v‖ ^ 2 ≤ B * (Metric.radius h σ p x ^ 2)⁻¹) ∧
      (∀ v : Fin 2 → E, (∀ j, (k.length y).size (p x) (v j) ≤ 1) →
        ‖T E g σ y (p x) v‖ ≤ B * Metric.radius h σ p x ^ (2 * μ))

variable [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    [FiberBundle F V] [VectorBundle ℂ F V]

/-- The estimates on both frames have constants independent of the level. -/
theorem SmallMetric.band (hs : SmallMetric k g h σ p μ)
    (hK : IsCompact K) (hpK : ∀ x, p x ∈ K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hne : ∀ x, σ (p x) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ x ∈ Mass.band (Metric.logWeight g σ p) s,
      ∃ y : {y | σ y = 0}, p x ∈ (chartAt E y.val).source ∧
        ∀ v : E, (k.length y).size (p x) v ≤ 1 →
          |thetaEntry (T E g σ y (p x)) v| ≤ C * Real.exp (-(μ : ℝ) * s) ∧
          |gradEntry (G E g σ y (p x)) v| ≤ C * Real.exp s := by
  obtain ⟨B,hB,hb⟩ := hs
  obtain ⟨a,d,ha,hd,hc⟩ := Metric.squared_comparison g h σ p hK hpK hne
  let C := max (B * (a⁻¹ * Real.exp 3) ^ μ) (B * (d * Real.exp 3))
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [Metric.band_approach g σ p hK hpK hσ _ hb] with s hband
  intro x hx
  obtain ⟨y,hy,hg,ht⟩ := hband hx
  obtain ⟨h₁,h₂⟩ := powers_on_band μ ha hd (hc x).1 (hc x).2 hx
  refine ⟨y,hy,?_⟩
  intro v hv
  constructor
  · refine (unit_curvature ht hv).trans ((mul_le_mul_of_nonneg_left h₂ hB.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · refine (unit_gradient hg hv).trans ((mul_le_mul_of_nonneg_left h₁ hB.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

section Frame
variable {R : Type} [Ring R] [MeasurableSpace X]
    {D : Calculus R} {I : Integration D} {ν : Measure X}
    {u f : X → ℝ} {χ : ℝ → ℝ} {s a b : ℝ}
    {vol : Volume I ν u} {q : Level vol f χ s} {x : X} {H : ι → ℝ}
    {θ : Piece E 2} {d : E →L[ℝ] ℝ} {l : E → ℝ}

/-- Apply a common pair of bounds to two independently chosen unitary frames. -/
def frame_of_units (w : UnitAxes q x H θ d l)
    (hb : ∀ v : E, l v ≤ 1 → |thetaEntry θ v| ≤ a ∧ |gradEntry d v| ≤ b) :
    Coefficients.Frame q x H a b where
  gradH := gradEntry d ∘ w.h
  curvH := thetaEntry θ ∘ w.h
  gradTheta := gradEntry d ∘ w.t
  curvTheta := thetaEntry θ ∘ w.t
  positive _ := gradEntry_nonneg _ _
  curvH_le i := (hb _ (w.bound_h i)).1
  curvTheta_le i := (hb _ (w.bound_t i)).1
  gradTheta_le i := (hb _ (w.bound_t i)).2
  radial_eq := w.radial_eq
  trace_eq := w.trace_eq
  mixed_eq := w.mixed_eq
  gc_eq := w.gc_eq
  square_eq := w.square_eq
  g_eq := w.g_eq
  t_eq := w.t_eq

end Frame

end DivisorNeighborhoods.Kahler
