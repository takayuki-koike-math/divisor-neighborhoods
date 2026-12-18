module

public import DivisorNeighborhoods.MassIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Retaining the volume of the moving band in §4

The argument of (4.12)–(4.16) also gives a bound with the volume of
the band itself. This factor tends to zero. We use the refinement
separately from the strict inequality in version 7.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DivisorNeighborhoods.Mass

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u ψ : α → ℝ} {χ : ℝ → ℝ} {f : α → ℝ≥0∞} {C μ b s : ℝ}

theorem measurable_band (hψ : Measurable ψ) (s : ℝ) : MeasurableSet (band ψ s) :=
  measurableSet_le (continuous_abs.measurable.comp (hψ.sub (show Measurable (fun _ : α => s) from measurable_const))) measurable_const

/-- No monotonicity of the bands is used. Only one upper tail needs
to have finite measure. -/
theorem band_measure_tendsto (hψ : Measurable ψ)
    (hf : ∃ t, ν {x | t ≤ ψ x} ≠ ⊤) :
    Tendsto (fun s => ν (band ψ s)) atTop (𝓝 0) := by
  let V := fun t : ℝ => {x | t - 3 ≤ ψ x}
  have ho : ∀ t, NullMeasurableSet (V t) ν :=
    fun t => (measurableSet_le measurable_const hψ).nullMeasurableSet
  have hm : Antitone V := fun _ _ h _ hx => (sub_le_sub_right h _).trans hx
  have hk : ∃ s, ν (V s) ≠ ⊤ := by
    obtain ⟨t,ht⟩ := hf
    exact ⟨t+3,by simpa [V] using ht⟩
  have hi : (⋂ t, V t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : ψ x + 4 - 3 ≤ ψ x := mem_iInter.mp hx (ψ x + 4)
    linarith
  have hv := tendsto_measure_iInter_atTop ho hm hk
  rw [hi,measure_empty] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => zero_le) ?_
  exact Eventually.of_forall fun s => measure_mono (show band ψ s ⊆ V s from
    fun x hx => by
      change s - 3 ≤ ψ x
      linarith [(abs_le.mp (show |ψ x - s| ≤ 3 from hx)).1])

variable [IsFiniteMeasure ν]

theorem band_volume_tendsto (ν : Measure α) [IsFiniteMeasure ν] (hψ : Measurable ψ) :
    Tendsto (fun s => ν.real (band ψ s)) atTop (𝓝 0) := by
  have ht := band_measure_tendsto (ν := ν) hψ ⟨0,measure_ne_top _ _⟩
  simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

variable {M : ℝ} {g : ℝ≥0∞}

/-- The signed second integral is bounded by the integral of a constant
on the band. This keeps the factor lost upon enlarging it to the domain. -/
theorem second_on_band {p : α → ℝ} {L : ℝ}
    (hψ : Measurable ψ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ M)
    (hp : Integrable (fun x => u x * p x) ν)
    (hoff : ∀ x ∉ band ψ s, p x = 0)
    (hbound : ∀ x ∈ band ψ s, p x ≤ C * L) :
    (∫ x, u x * p x ∂ν) ≤ (ν.real (band ψ s) * C) * M * L := by
  have hm := measurable_band hψ s
  calc
    (∫ x, u x * p x ∂ν) ≤ ∫ x, (band ψ s).indicator (fun _ => M * (C * L)) x ∂ν := by
      apply integral_mono hp ((integrable_const _).indicator hm)
      intro x
      by_cases hx : x ∈ band ψ s
      · rw [indicator_of_mem hx]
        exact (mul_le_mul_of_nonneg_left (hbound x hx) (hu x hx).1).trans
          (mul_le_mul_of_nonneg_right (hu x hx).2 (mul_nonneg hC hL))
      simp only [indicator_of_notMem hx,hoff x hx,mul_zero,le_refl]
    _ = _ := by rw [integral_indicator hm,setIntegral_const,smul_eq_mul]; ring

theorem BandData.radial_bound (d : BandData ν u ψ g C μ s) (hψ : Measurable ψ)
    (hC : 0 ≤ C) (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ M) :
    (∫ x, d.radial x ∂ν) ≤
      (ν.real (band ψ s) * C) * M * Real.exp (-(μ-1) * s) := by
  rw [d.radial_ibp]
  exact second_on_band hψ hC (Real.exp_pos _).le hu d.int_dradial
    (fun x hx => (d.off_band x hx).2.1) d.dradial_bound

theorem BandData.trace_bound (d : BandData ν u ψ g C μ s) (hψ : Measurable ψ)
    (hC : 0 ≤ C) (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ M) :
    (∫ x, d.trace x ∂ν) ≤
      (ν.real (band ψ s) * C) * M * Real.exp s := by
  rw [d.trace_ibp]
  exact second_on_band hψ hC (Real.exp_pos _).le hu d.int_dtrace
    (fun x hx => (d.off_band x hx).2.2) d.dtrace_bound

/-- Equation (4.16) with the additional volume factor. Both terms
contribute the same exponential. -/
theorem BandData.key_on_band (d : BandData ν u ψ g C μ s) (hψ : Measurable ψ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ M) :
    g ≤ ENNReal.ofReal (2 * C^2 * M^2 * Real.exp (-(μ-1) * s) * ν.real (band ψ s)) := by
  refine (d.split hC hM hu).trans (ENNReal.ofReal_le_ofReal ?_)
  have a := mul_le_mul_of_nonneg_left (d.radial_bound hψ hC hu) (mul_nonneg hC hM)
  have b' := mul_le_mul_of_nonneg_left (d.trace_bound hψ hC hu)
    (mul_nonneg (mul_nonneg hC hM) (Real.exp_pos (-μ*s)).le)
  refine (add_le_add a b').trans_eq ?_
  rw [show -(μ-1)*s = -μ*s+s by ring, Real.exp_add]
  ring

/-- v7's height on the band. We use the value 1 on an empty band. -/
def height (u ψ : α → ℝ) (s : ℝ) : ℝ := 1 + sSup (u '' band ψ s)

omit [MeasurableSpace α] in
theorem height_empty (he : band ψ s = ∅) : height u ψ s = 1 := by
  simp [height,he]

omit [MeasurableSpace α] in
theorem height_bounds (hM : 0 ≤ M) (hu : ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ M) :
    1 ≤ height u ψ s ∧ height u ψ s ≤ 1 + M ∧
      ∀ x ∈ band ψ s, 0 ≤ u x ∧ u x ≤ height u ψ s := by
  have hb : ∀ y ∈ u '' band ψ s, y ≤ M := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hu x hx).2
  have hn : 0 ≤ sSup (u '' band ψ s) := Real.sSup_nonneg (by
    rintro _ ⟨x,hx,rfl⟩
    exact (hu x hx).1)
  refine ⟨le_add_of_nonneg_right hn,add_le_add_right (Real.sSup_le hb hM) _,?_⟩
  exact fun x hx => ⟨(hu x hx).1,(le_csSup ⟨M,hb⟩ (mem_image_of_mem _ hx)).trans
    (le_add_of_nonneg_left zero_le_one)⟩

end DivisorNeighborhoods.Mass
