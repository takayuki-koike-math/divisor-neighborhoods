module

public import DivisorNeighborhoods.Mass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From signed integration by parts to the band estimates

All functions here are densities relative to a finite volume measure on
the punctured neighborhood. The signed terms on the right sides of
(4.10), (4.14) and (4.15) are integrated as real-valued functions. Only
the original nonnegative mass uses an extended integral.

The geometric input consists of the integration by parts identities and
pointwise estimates for their coefficients. We prove the resulting
integral inequalities and uniformity of the constant as the band moves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace DivisorNeighborhoods.Mass

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u ψ : α → ℝ} {χ : ℝ → ℝ} {f : α → ℝ≥0∞} {C μ b s : ℝ}

/-- The band Aμ(s) used before (4.11). -/
def band (ψ : α → ℝ) (s : ℝ) : Set α := {x | |ψ x - s| ≤ 3}

/-- Scalar densities in the two integrations by parts on one band.

* `first` multiplies u in (4.10).
* `radial` and `trace` include κ and are the two nonnegative
  densities in (4.12).
* `dradial` and `dtrace` multiply u after both transfers of ddᶜ.
  They can have either sign.

The coefficient bounds are local on the band. No pointwise upper bound
for the complex Hessian of u occurs in this structure. -/
structure BandData (ν : Measure α) (u ψ : α → ℝ) (g : ℝ≥0∞) (C μ s : ℝ) where
  first : α → ℝ
  radial : α → ℝ
  trace : α → ℝ
  dradial : α → ℝ
  dtrace : α → ℝ
  int_first : Integrable (fun x => u x * first x) ν
  int_radial : Integrable radial ν
  int_trace : Integrable trace ν
  int_dradial : Integrable (fun x => u x * dradial x) ν
  int_dtrace : Integrable (fun x => u x * dtrace x) ν
  first_ibp : g = ENNReal.ofReal (∫ x, u x * first x ∂ν)
  radial_ibp : (∫ x, radial x ∂ν) = ∫ x, u x * dradial x ∂ν
  trace_ibp : (∫ x, trace x ∂ν) = ∫ x, u x * dtrace x ∂ν
  radial_nonneg : ∀ x, 0 ≤ radial x
  trace_nonneg : ∀ x, 0 ≤ trace x
  off_band : ∀ x ∉ band ψ s, first x = 0 ∧ dradial x = 0 ∧ dtrace x = 0
  first_bound : ∀ x ∈ band ψ s, first x ≤ C * (radial x + Real.exp (-μ * s) * trace x)
  dradial_bound : ∀ x ∈ band ψ s, dradial x ≤ C * Real.exp (-(μ - 1) * s)
  dtrace_bound : ∀ x ∈ band ψ s, dtrace x ≤ C * Real.exp s

variable {M : ℝ} {g : ℝ≥0∞}

/-- The nonnegative densities control the signed first integral, (4.12). -/
theorem BandData.split (d : BandData ν u ψ g C μ s) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ M) :
    g ≤ ENNReal.ofReal
      (C * M * (∫ x, d.radial x ∂ν) + C * M * Real.exp (-μ * s) * (∫ x, d.trace x ∂ν)) := by
  refine d.first_ibp.le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hp := d.int_radial.const_mul (C * M)
  have ht := d.int_trace.const_mul (C * M * Real.exp (-μ * s))
  rw [← integral_const_mul, ← integral_const_mul (C * M * Real.exp (-μ * s)),
    ← integral_add hp ht]
  apply integral_mono d.int_first (hp.add ht)
  intro x
  change u x * d.first x ≤ C * M * d.radial x + C * M * Real.exp (-μ * s) * d.trace x
  have hr := d.radial_nonneg x
  have ht' := d.trace_nonneg x
  by_cases hx : x ∈ band ψ s
  · have h₁ := mul_le_mul_of_nonneg_left (d.first_bound x hx) (hu x hx).1
    have h₂ := mul_le_mul_of_nonneg_right (hu x hx).2
      (show 0 ≤ C * (d.radial x + Real.exp (-μ * s) * d.trace x) by positivity)
    exact (h₁.trans h₂).trans_eq (by ring)
  · simp only [(d.off_band x hx).1, mul_zero]
    positivity

variable [IsFiniteMeasure ν]

/-- Uniform volume estimate for either signed term after the second
integration by parts, used for (4.14) and (4.15). -/
theorem second_integral_bound {p : α → ℝ} {L : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ M)
    (hp : Integrable (fun x => u x * p x) ν)
    (hoff : ∀ x ∉ band ψ s, p x = 0)
    (hbound : ∀ x ∈ band ψ s, p x ≤ C * L) :
    (∫ x, u x * p x ∂ν) ≤ (ν.real Set.univ * C) * M * L := by
  calc
    (∫ x, u x * p x ∂ν) ≤ ∫ _x, M * (C * L) ∂ν := by
      apply integral_mono hp (integrable_const _)
      intro x
      by_cases hx : x ∈ band ψ s
      · exact (mul_le_mul_of_nonneg_left (hbound x hx) (hu x hx).1).trans
          (mul_le_mul_of_nonneg_right (hu x hx).2 (by positivity))
      · simp only [hoff x hx, mul_zero]
        positivity
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

/-- Simultaneous estimates with one constant, independent of s. It
suffices to have a pointwise upper bound on u throughout each band. -/
theorem BandEstimates.of_integrations {A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hgrowth : ∀ᶠ s : ℝ in atTop, ∀ x ∈ band ψ s,
      0 ≤ u x ∧ u x ≤ A * Real.exp (b * s / 2))
    (hdata : ∀ᶠ s in atTop, Nonempty (BandData ν u ψ (truncated ν f ψ χ s) C μ s)) :
    BandEstimates (truncated ν f ψ χ) μ b := by
  let K := max A (max C (ν.real Set.univ * C))
  have hA' : A ≤ K := le_max_left _ _
  have hC' : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hvol : ν.real Set.univ * C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hA.trans hA', ?_⟩
  filter_upwards [hgrowth, hdata] with s hu hd
  obtain ⟨d⟩ := hd
  let M := A * Real.exp (b * s / 2)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M, ∫ x, d.radial x ∂ν, ∫ x, d.trace x ∂ν, hM,
    mul_le_mul_of_nonneg_right hA' (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · have hr : 0 ≤ ∫ x, d.radial x ∂ν := integral_nonneg d.radial_nonneg
    have ht : 0 ≤ ∫ x, d.trace x ∂ν := integral_nonneg d.trace_nonneg
    have hCM := mul_le_mul_of_nonneg_right hC' hM
    exact (d.split hC hM hu).trans (ENNReal.ofReal_le_ofReal
      (add_le_add (mul_le_mul_of_nonneg_right hCM hr)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCM (Real.exp_pos _).le) ht)))
  · rw [d.radial_ibp]
    exact (second_integral_bound hC hM (Real.exp_pos _).le hu d.int_dradial
      (fun x hx => (d.off_band x hx).2.1) d.dradial_bound).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvol hM) (Real.exp_pos _).le)
  · rw [d.trace_ibp]
    exact (second_integral_bound hC hM (Real.exp_pos _).le hu d.int_dtrace
      (fun x hx => (d.off_band x hx).2.2) d.dtrace_bound).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvol hM) (Real.exp_pos _).le)

/-- The lower comparison for the squared radius in (4.11), obtained
from the upper metric comparison in (4.5). -/
theorem band_radius_lower {a r t : ℝ} (ha : 0 < a) (ht : |t - s| ≤ 3)
    (hmetric : Real.exp (-t) ≤ a * r ^ 2) :
    Real.exp (-3) / a * Real.exp (-s) ≤ r ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ ha, mul_comm (r ^ 2), ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).2])).trans hmetric

/-- Transfer the power growth in (4.1) to the exponential growth in s
used after (4.16). Only the lower radius comparison is required. -/
theorem band_growth {r t v a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (ht : |t - s| ≤ 3) (hmetric : Real.exp (-t) ≤ a * r ^ 2)
    (hu : v ≤ C * r ^ (-b)) :
    v ≤ C * (Real.exp (-3) / a) ^ (-b / 2) * Real.exp (b * s / 2) := by
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity)
    (band_radius_lower ha ht hmetric) (show -b / 2 ≤ 0 by linarith)
  have hsq : (r ^ 2) ^ (-b / 2) = r ^ (-b) := by
    rw [← Real.rpow_natCast_mul hr, Nat.cast_ofNat, show (2 : ℝ) * (-b / 2) = -b by ring]
  rw [hsq, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    show -s * (-b / 2) = b * s / 2 by ring] at hpow
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left hpow hC)

/-- The signed integration identities and pointwise band bounds give
the uniform scalar estimates required by the mass argument. The
pointwise assumptions on the radius and the function are only needed
on bands sufficiently close to the divisor. -/
theorem BandEstimates.of_power_growth {r : α → ℝ} {a B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hmetric : ∀ᶠ s in atTop, ∀ x ∈ band ψ s,
      0 ≤ r x ∧ Real.exp (-(ψ x)) ≤ a * (r x) ^ 2 ∧ 0 ≤ u x ∧ u x ≤ B * (r x) ^ (-b))
    (hdata : ∀ᶠ s in atTop, Nonempty (BandData ν u ψ (truncated ν f ψ χ s) C μ s)) :
    BandEstimates (truncated ν f ψ χ) μ b := by
  refine BandEstimates.of_integrations (A := B * (Real.exp (-3) / a) ^ (-b / 2))
    hC (by positivity) ?_ hdata
  filter_upwards [hmetric] with s hs
  intro x hx
  obtain ⟨hr, hm, hu, hg⟩ := hs x hx
  exact ⟨hu, band_growth hr ha hB hb hx hm hg⟩

/-- Lemma 4.2 with the geometric input expressed via the pointwise
estimates and the signed integration identities in `BandData`. -/
theorem mass_zero_of_power_growth {r : α → ℝ} {a B : ℝ}
    (hf : Measurable f) (hψ : Measurable ψ) (hχ : Cutoff χ)
    (ha : 0 < a) (hB : 0 ≤ B) (hb : 0 ≤ b) (hC : 0 ≤ C) (hgap : b + 1 < μ)
    (hmetric : ∀ᶠ s in atTop, ∀ x ∈ band ψ s,
      0 ≤ r x ∧ Real.exp (-(ψ x)) ≤ a * (r x) ^ 2 ∧ 0 ≤ u x ∧ u x ≤ B * (r x) ^ (-b))
    (hdata : ∀ᶠ s in atTop, Nonempty (BandData ν u ψ (truncated ν f ψ χ s) C μ s)) :
    (∫⁻ x, f x ∂ν) = 0 :=
  mass_zero hf hψ hχ hgap (BandEstimates.of_power_growth ha hB hb hC hmetric hdata)

end DivisorNeighborhoods.Mass
