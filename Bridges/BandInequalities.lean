module

public import Bridges.BandExpressions

/-!
# The split, the second estimates and the final inequality in §4

The two ordinary integrals are defined using matrix entries in the
point charts. All four inequalities refer to the same cutoff. We use
the height 1 + sup u of version 7 and retain the band volume.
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


variable {n : ℕ} {X : Type} [MeasurableSpace X] {ν : Measure X}
    {u ψ : X → ℝ} {χ : ℝ → ℝ} {s C B b μ : ℝ} {A U P G : X → Mat n}

/-- The numerical content at a fixed level, after eliminating the
geometric auxiliary variables. Here R and T denote the two integrals
on the right-hand side of (4.12). -/
def BandInequalities (ν : Measure X) (u ψ : X → ℝ) (χ : ℝ → ℝ)
    (s C μ : ℝ) (A U P G : X → Mat n) : Prop :=
  let M := Mass.height u ψ s
  let volA := ν.real (Mass.band ψ s)
  let W := mixedMass ν ψ χ A U s
  let R := ∫ x, radialDensity ψ χ A U G s x ∂ν
  let T := ∫ x, traceOnBand ψ χ A U s x ∂ν
  MatrixIntegrations ν u ψ χ s A U P G ∧
  W = ENNReal.ofReal (∫ x, firstTerm u ψ χ s A U P G x ∂ν) ∧
  (∀ x ∈ Mass.band ψ s, 0 ≤ u x ∧ u x ≤ M) ∧ 0 ≤ R ∧ 0 ≤ T ∧
  W ≤ ENNReal.ofReal (C * M * R + C * M * Real.exp (-μ * s) * T) ∧
  R ≤ volA * C * M * Real.exp (-(μ - 1) * s) ∧
  T ≤ volA * C * M * Real.exp s ∧
  W ≤ ENNReal.ofReal (2 * C ^ 2 * M ^ 2 * Real.exp (-(μ - 1) * s) * volA)

variable [IsFiniteMeasure ν]

theorem BandExpressions.inequalities (he : BandExpressions ν u ψ χ s C μ A U P G)
    (hi : MatrixIntegrations ν u ψ χ s A U P G) (hψ : Measurable ψ)
    (hC : 0 ≤ C) (hM : 1 ≤ Mass.height u ψ s)
    (hu : ∀ x ∈ Mass.band ψ s, 0 ≤ u x ∧ u x ≤ Mass.height u ψ s) :
    BandInequalities ν u ψ χ s C μ A U P G := by
  obtain ⟨d,h⟩ := he
  have h₁ := funext fun x => (h x).1
  have h₂ : d.radial = radialDensity ψ χ A U G s := funext fun x => (h x).2.1
  have h₃ : d.trace = traceOnBand ψ χ A U s := funext fun x => (h x).2.2.1
  have hM' := zero_le_one.trans hM
  unfold BandInequalities
  rw [← h₂, ← h₃]
  exact ⟨hi,d.first_ibp.trans (by rw [h₁]),hu,integral_nonneg d.radial_nonneg,
    integral_nonneg d.trace_nonneg,d.split hC hM' hu,d.radial_bound hψ hC hu,
    d.trace_bound hψ hC hu,d.key_on_band hψ hC hM' hu⟩

/-- Uniform constants controlling (4.12), (4.14), (4.15), (4.16)
and the last growth estimate. -/
def UniformBands (ν : Measure X) (u ψ : X → ℝ) (χ : ℝ → ℝ)
    (μ b : ℝ) (A U P G : X → Mat n) : Prop :=
  ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ s in atTop,
    1 ≤ Mass.height u ψ s ∧ Mass.height u ψ s ≤ B * Real.exp (b * s / 2) ∧
    BandInequalities ν u ψ χ s C μ A U P G ∧
    mixedMass ν ψ χ A U s ≤ ENNReal.ofReal (2 * C ^ 2 * B ^ 2 * (Real.exp ((b + 1 - μ) * s) * ν.real (Mass.band ψ s)))

theorem MatrixBands.uniform (h : MatrixBands ν u ψ χ μ A U P G)
    (hψ : Measurable ψ) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hg : ∀ᶠ s in atTop, ∀ x ∈ Mass.band ψ s, 0 ≤ u x ∧ u x ≤ B * Real.exp (b * s / 2)) :
    UniformBands ν u ψ χ μ b A U P G := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,1 + B,hc,by positivity,?_⟩
  filter_upwards [he,hg,eventually_ge_atTop 0] with s hs hu hs'
  obtain ⟨hm,hM,hv⟩ := Mass.height_bounds (by positivity) hu
  have h₁ : 1 ≤ Real.exp (b * s / 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hh : Mass.height u ψ s ≤ (1 + B) * Real.exp (b * s / 2) := by
    rw [add_mul,one_mul]
    exact hM.trans (add_le_add h₁ le_rfl)
  refine ⟨hm,hh,hs.2.inequalities hs.1 hψ hc hm hv,?_⟩
  obtain ⟨d,_⟩ := hs.2
  exact d.exponential_on_band hψ hc (by positivity) fun x hx =>
    ⟨(hv x hx).1,(hv x hx).2.trans hh⟩

/-- At the endpoint the exponential need no longer provide decay. -/
theorem UniformBands.tendsto_zero (h : UniformBands ν u ψ χ μ b A U P G)
    (hψ : Measurable ψ) (hgap : b + 1 ≤ μ) :
    Tendsto (mixedMass ν ψ χ A U) atTop (𝓝 0) := by
  obtain ⟨c,d,_,_,h⟩ := h
  have he := ENNReal.tendsto_ofReal ((Mass.weighted_band_tendsto ν hψ hgap).const_mul (2 * c ^ 2 * d ^ 2))
  rw [mul_zero, ENNReal.ofReal_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le) (h.mono fun _ hs => hs.2.2.2)

end DivisorNeighborhoods.Lecture
