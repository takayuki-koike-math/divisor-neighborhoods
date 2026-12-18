module

public import DivisorNeighborhoods.BandVolume
public import DivisorNeighborhoods.Growth

/-!
# Endpoint of the band estimate in Lemma 4.2

In the proof in version 7 one takes μ > b + 1. Keeping the volume of
the moving band in the same proof allows μ = b + 1. No a priori
integrability of the square of the Levi form is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Asymptotics Set
open scoped ENNReal Topology

namespace DivisorNeighborhoods.Mass

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {u ψ : α → ℝ} {χ : ℝ → ℝ} {f : α → ℝ≥0∞} {C B μ b s : ℝ}
    {g : ℝ≥0∞}

/-- Keep the three factors in (4.16) separate. This also works if the
growth exponent is too large but the bands decay sufficiently fast. -/
theorem BandData.exponential_on_band (d : BandData ν u ψ g C μ s)
    (hψ : Measurable ψ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ B * Real.exp (b * s / 2)) :
    g ≤ ENNReal.ofReal (2 * C^2 * B^2 *
      (Real.exp ((b + 1 - μ) * s) * ν.real (band ψ s))) := by
  refine (d.key_on_band hψ hC (by positivity) hu).trans_eq ?_
  congr 1
  rw [show (b + 1 - μ) * s = -(μ-1) * s + (b*s/2 + b*s/2) by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem weighted_band_tendsto (ν : Measure α) [IsFiniteMeasure ν] (hψ : Measurable ψ)
    (hgap : b + 1 ≤ μ) :
    Tendsto (fun s => Real.exp ((b + 1 - μ) * s) * ν.real (band ψ s)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (band_volume_tendsto ν hψ)
  · exact Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact mul_le_of_le_one_left measureReal_nonneg (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgap) hs))

theorem mass_zero_of_weighted_bands (hf : Measurable f) (hψ : Measurable ψ) (hχ : Cutoff χ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hg : ∀ᶠ s in atTop, ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ B * Real.exp (b*s/2))
    (hd : ∀ᶠ s in atTop, Nonempty (BandData ν u ψ (truncated ν f ψ χ s) C μ s))
    (hv : Tendsto (fun s => Real.exp ((b + 1 - μ) * s) * ν.real (band ψ s)) atTop (𝓝 0)) :
    (∫⁻ x, f x ∂ν) = 0 := by
  have he := ENNReal.tendsto_ofReal (hv.const_mul (2 * C^2 * B^2))
  rw [mul_zero, ENNReal.ofReal_zero] at he
  refine tendsto_nhds_unique (truncated_tendsto hf hψ hχ)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => bot_le) ?_)
  filter_upwards [hg,hd] with s hu h
  exact h.some.exponential_on_band hψ hC hB hu

/-- The endpoint refinement of the scalar mass lemma. -/
theorem mass_zero_at_endpoint (hf : Measurable f) (hψ : Measurable ψ) (hχ : Cutoff χ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hgap : b + 1 ≤ μ)
    (hg : ∀ᶠ s in atTop, ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ B * Real.exp (b*s/2))
    (hd : ∀ᶠ s in atTop, Nonempty (BandData ν u ψ (truncated ν f ψ χ s) C μ s)) :
    (∫⁻ x, f x ∂ν) = 0 :=
  mass_zero_of_weighted_bands hf hψ hχ hC hB hg hd (weighted_band_tendsto ν hψ hgap)

end DivisorNeighborhoods.Mass

namespace DivisorNeighborhoods.Growth.MetricInput

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {l : Filter X} {r u : X → ℝ} {L : X → ι → ℝ} {μ : ℕ} {b : ℝ}
    (h : MetricInput ν l r u L μ)

include h in
theorem band_power (hb : 0 ≤ b) (hu : ∀ᶠ x in l, 0 ≤ u x) (hg : u =O[l] Order.power r b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ x ∈ Mass.band h.ψ s,
      0 ≤ u x ∧ u x ≤ B * Real.exp (b*s/2) := by
  obtain ⟨B,hB,hpow⟩ := hg.exists_pos
  have ha := h.apos
  refine ⟨B * (Real.exp (-3) / h.a)^(-b/2),by positivity,?_⟩
  filter_upwards [h.approach _ (h.comparison.and (hu.and hpow.bound))] with s hs
  intro x hx
  obtain ⟨⟨hr,hc⟩,hv,hu'⟩ := hs hx
  refine ⟨hv,Mass.band_growth hr ha hB.le hb hx hc ?_⟩
  simpa only [Order.power, Real.norm_eq_abs, abs_of_nonneg hv,
    abs_of_nonneg (Real.rpow_nonneg hr (-b))] using hu'

include h in
theorem endpoint [IsFiniteMeasure ν] (hf : Measurable (density ∘ L))
    (hb : 0 ≤ b) (hu : ∀ᶠ x in l, 0 ≤ u x) (hg : u =O[l] Order.power r b)
    (hgap : b + 1 ≤ (μ : ℝ)) :
    (∫⁻ x, density (L x) ∂ν) = 0 := by
  obtain ⟨_,hc,hg'⟩ := h.band_power hb hu hg
  exact Mass.mass_zero_at_endpoint hf h.meas h.cutoff h.Cnonneg hc hgap hg' h.data

end DivisorNeighborhoods.Growth.MetricInput
