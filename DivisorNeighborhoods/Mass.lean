module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Vanishing of the Levi mass (v7, Lemma 4.2)

The measure is on the punctured neighborhood. The nonnegative density `f`
represents the form `(ddᶜ u)² ∧ ω^(n-2)`. Extended integrals allow infinite
total mass before applying the estimates.

`BandEstimates` records the scalar bounds after the two integrations by
parts. The proof from those bounds to zero mass needs no differential
geometry. In particular it uses only one choice of the order μ.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace DivisorNeighborhoods.Mass

/-! ## The two cutoffs in (4.8)–(4.12) -/

/-- Order properties needed of the cutoff χ. -/
structure Cutoff (χ : ℝ → ℝ) : Prop where
  mono : Monotone χ
  left : ∀ t, t ≤ -1 → χ t = 0
  right : ∀ t, 1 ≤ t → χ t = 1

/-- The hypotheses admit a smooth cutoff. -/
theorem exists_smooth_cutoff : ∃ χ : ℝ → ℝ, Cutoff χ ∧ ContDiff ℝ ∞ χ :=
  ⟨Real.smoothTransition,
    ⟨Real.smoothTransition.monotone,
      fun _ ht => Real.smoothTransition.zero_of_nonpos (by linarith),
      fun _ ht => Real.smoothTransition.one_of_one_le ht⟩,
    Real.smoothTransition.contDiff⟩

variable {χ : ℝ → ℝ}

theorem Cutoff.nonneg (h : Cutoff χ) (t : ℝ) : 0 ≤ χ t := by
  rcases le_total t (-1) with ht | ht
  · exact (h.left t ht).ge
  · exact (h.left _ le_rfl).symm.le.trans (h.mono ht)

theorem Cutoff.le_one (h : Cutoff χ) (t : ℝ) : χ t ≤ 1 := by
  rcases le_total 1 t with ht | ht
  · exact (h.right t ht).le
  · exact (h.mono ht).trans (h.right _ le_rfl).le

/-- The wider cutoff in Figure 1. Its argument is ψ − s. -/
def kappa (χ : ℝ → ℝ) (t : ℝ) : ℝ := χ (2 - t) - χ (-2 - t)

theorem Cutoff.kappa_bounds (h : Cutoff χ) (t : ℝ) :
    0 ≤ kappa χ t ∧ kappa χ t ≤ 1 :=
  ⟨sub_nonneg.mpr (h.mono (by linarith)),
    (sub_le_self _ (h.nonneg _)).trans (h.le_one _)⟩

theorem Cutoff.kappa_one (h : Cutoff χ) {t : ℝ} (ht : |t| ≤ 1) :
    kappa χ t = 1 := by
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  rw [kappa, h.right _ (by linarith), h.left _ (by linarith), sub_zero]

theorem Cutoff.kappa_zero (h : Cutoff χ) {t : ℝ} (ht : 3 ≤ |t|) :
    kappa χ t = 0 := by
  rcases le_abs.mp ht with hp | hn
  · rw [kappa, h.left _ (by linarith), h.left _ (by linarith), sub_self]
  · rw [kappa, h.right _ (by linarith), h.right _ (by linarith), sub_self]

/-- A bounded derivative supported on the inner band is controlled by κ. -/
theorem Cutoff.dominated_by_kappa (h : Cutoff χ) {d : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, |d t| ≤ C) (hsupp : ∀ t, 1 < |t| → d t = 0) (t : ℝ) :
    |d (-t)| ≤ C * kappa χ t := by
  rcases le_or_gt |t| 1 with ht | ht
  · rw [h.kappa_one ht, mul_one]
    exact hd _
  · rw [hsupp _ (by simpa using ht), abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hd t)) (h.kappa_bounds _).1

/-! ## Monotone convergence of the truncated integrals -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {f : α → ℝ≥0∞} {ψ : α → ℝ}

/-- Equation (4.8), expressed as an extended nonnegative integral. -/
def truncated (ν : Measure α) (f : α → ℝ≥0∞) (ψ : α → ℝ) (χ : ℝ → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (χ (s - ψ x)) * f x ∂ν

theorem truncated_mono (hχ : Cutoff χ) : Monotone (truncated ν f ψ χ) := by
  intro s t hst
  apply lintegral_mono
  intro x
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (hχ.mono (sub_le_sub hst le_rfl))) bot_le

theorem truncated_le (hχ : Cutoff χ) (s : ℝ) :
    truncated ν f ψ χ s ≤ ∫⁻ x, f x ∂ν := by
  apply lintegral_mono
  intro x
  have h : ENNReal.ofReal (χ (s - ψ x)) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (hχ.le_one (s - ψ x))
  exact (mul_le_mul_of_nonneg_right h bot_le).trans (one_mul _).le

/-- Equation (4.9). The total mass need not be finite. -/
theorem truncated_tendsto (hf : Measurable f) (hψ : Measurable ψ) (hχ : Cutoff χ) :
    Tendsto (truncated ν f ψ χ) atTop (𝓝 (∫⁻ x, f x ∂ν)) := by
  let g : ℕ → α → ℝ≥0∞ := fun n x => ENNReal.ofReal (χ (n - ψ x)) * f x
  have hg : ∀ n, Measurable (g n) := fun n =>
    (hχ.mono.measurable.comp (measurable_const.sub hψ)).ennreal_ofReal.mul hf
  have hm : Monotone g := by
    intro m n hmn x
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (hχ.mono (sub_le_sub hmn' le_rfl))) bot_le
  have hsup (x : α) : (⨆ n, g n x) = f x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (ψ x + 1)
    have heq (m : ℕ) (hmn : n ≤ m) : g m x = f x := by
      have : (n : ℝ) ≤ m := Nat.cast_le.mpr hmn
      simp [g, hχ.right ((m : ℝ) - ψ x) (by linarith)]
    refine le_antisymm (iSup_le fun m => ?_)
      ((heq n le_rfl).symm.le.trans (le_iSup (fun i => g i x) n))
    exact (hm (le_max_left m n) x).trans (heq _ (le_max_right m n)).le
  have hfull : (⨆ s, truncated ν f ψ χ s) = ∫⁻ x, f x ∂ν := by
    refine le_antisymm (iSup_le (truncated_le hχ)) ?_
    calc
      (∫⁻ x, f x ∂ν) = ∫⁻ x, ⨆ n, g n x ∂ν := by simp_rw [hsup]
      _ = ⨆ n, ∫⁻ x, g n x ∂ν := lintegral_iSup hg hm
      _ ≤ _ := iSup_le fun n => le_iSup (truncated ν f ψ χ) (n : ℝ)
  rw [← hfull]
  exact tendsto_atTop_iSup (truncated_mono hχ)


/-! ## From the integration by parts estimates to exponential decay -/

variable {μ b : ℝ} {G : ℝ → ℝ≥0∞}

/-- Scalar inputs from (4.12), (4.14), (4.15) and the bound on u in
the band. Here P and T are respectively the first and second integrals
on the right of (4.12). A common constant works for all large s. -/
structure BandEstimates (G : ℝ → ℝ≥0∞) (μ b : ℝ) : Prop where
  estimates : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop, ∃ M P T : ℝ,
    0 ≤ M ∧ M ≤ C * Real.exp (b * s / 2) ∧
    G s ≤ ENNReal.ofReal (C * M * P + C * M * Real.exp (-μ * s) * T) ∧
    P ≤ C * M * Real.exp (-(μ - 1) * s) ∧
    T ≤ C * M * Real.exp s

/-- Substituting (4.14) and (4.15) into (4.12) yields (4.16). -/
theorem key_estimate {C M P T s : ℝ} {g : ℝ≥0∞}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hsplit : g ≤ ENNReal.ofReal (C * M * P + C * M * Real.exp (-μ * s) * T))
    (hP : P ≤ C * M * Real.exp (-(μ - 1) * s))
    (hT : T ≤ C * M * Real.exp s) :
    g ≤ ENNReal.ofReal (2 * C ^ 2 * Real.exp (-(μ - 1) * s) * M ^ 2) := by
  refine hsplit.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
    (mul_le_mul_of_nonneg_left hT (by positivity))).trans_eq ?_
  rw [show -(μ - 1) * s = -μ * s + s by ring, Real.exp_add]
  ring

/-- Squaring the growth bound cancels exactly b units of exponential decay. -/
theorem BandEstimates.exponential_bound (h : BandEstimates G μ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in atTop,
      G s ≤ ENNReal.ofReal (K * Real.exp (-((μ - 1 - b) * s))) := by
  obtain ⟨C, hC, hband⟩ := h.estimates
  refine ⟨2 * C ^ 4, by positivity, ?_⟩
  filter_upwards [hband] with s hs
  obtain ⟨M, P, T, hM, hMb, hsplit, hP, hT⟩ := hs
  refine (key_estimate hC hM hsplit hP hT).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hMb 2) (by positivity)).trans_eq ?_
  rw [show -((μ - 1 - b) * s) = -(μ - 1) * s + (b * s / 2 + b * s / 2) by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- Decay in (4.16) forces the truncated masses to converge to zero. -/
theorem BandEstimates.tendsto_zero (h : BandEstimates G μ b) (hgap : b + 1 < μ) :
    Tendsto G atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := h.exponential_bound
  have hc : 0 < μ - 1 - b := by linarith
  have he : Tendsto (fun s : ℝ => Real.exp (-((μ - 1 - b) * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  have hk : Tendsto (fun s : ℝ => K * Real.exp (-((μ - 1 - b) * s))) atTop (𝓝 0) := by
    simpa using he.const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
    (Eventually.of_forall fun _ => bot_le) hK
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hk

/-- Lemma 4.2, (4.7), from the band estimates on the punctured neighborhood. -/
theorem mass_zero (hf : Measurable f) (hψ : Measurable ψ) (hχ : Cutoff χ)
    (hgap : b + 1 < μ) (hband : BandEstimates (truncated ν f ψ χ) μ b) :
    (∫⁻ x, f x ∂ν) = 0 :=
  tendsto_nhds_unique (truncated_tendsto hf hψ hχ) (hband.tendsto_zero hgap)

/-- Almost everywhere vanishing, before using continuity and full support. -/
theorem density_zero_ae (hf : Measurable f) (hψ : Measurable ψ) (hχ : Cutoff χ)
    (hgap : b + 1 < μ) (hband : BandEstimates (truncated ν f ψ χ) μ b) :
    f =ᵐ[ν] 0 :=
  (lintegral_eq_zero_iff hf).mp (mass_zero hf hψ hχ hgap hband)


/-- The pointwise conclusion used in Theorem 1.3(1) and Corollary 4.3. -/
theorem density_zero [TopologicalSpace α] [OpensMeasurableSpace α] [Measure.IsOpenPosMeasure ν]
    (hf : Continuous f) (hψ : Measurable ψ) (hχ : Cutoff χ)
    (hgap : b + 1 < μ) (hband : BandEstimates (truncated ν f ψ χ) μ b) :
    f = 0 :=
  Measure.eq_of_ae_eq (density_zero_ae hf.measurable hψ hχ hgap hband) hf continuous_const

/-! ## The two assertions in (4.17) -/

/-- The bulk integral in (4.3) increases to the full mass as t tends to
infinity. Finiteness of u on the punctured neighborhood suffices here. -/
theorem sublevel_tendsto (ν : Measure α) (f : α → ℝ≥0∞) (u : α → ℝ) :
    Tendsto (fun t : ℝ => ∫⁻ x in {x | u x < t}, f x ∂ν) atTop (𝓝 (∫⁻ x, f x ∂ν)) := by
  let B (t : ℝ) := ∫⁻ x in {x | u x < t}, f x ∂ν
  have hB : Monotone B := fun _ _ h => lintegral_mono_set (fun _ hx => lt_of_lt_of_le hx h)
  let S (n : ℕ) := {x | u x < n}
  have hS : Monotone S := by
    intro m n h x hx
    exact lt_of_lt_of_le (show u x < (m : ℝ) from hx) (Nat.cast_le.mpr h)
  have hU : (⋃ n, S n) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (exists_nat_gt (u x))
  have hs : (⨆ t, B t) = ∫⁻ x, f x ∂ν := by
    refine le_antisymm (iSup_le fun t => setLIntegral_le_lintegral _ _) ?_
    calc
      (∫⁻ x, f x ∂ν) = ∫⁻ x in ⋃ n, S n, f x ∂ν := by rw [hU, Measure.restrict_univ]
      _ = ⨆ n, ∫⁻ x in S n, f x ∂ν := setLIntegral_iUnion_of_directed f hS.directed_le
      _ ≤ _ := iSup_le fun n => le_iSup B (n : ℝ)
  rw [← hs]
  exact tendsto_atTop_iSup hB

variable {u : α → ℝ} {regular : Set ℝ} {F : ℝ → ℝ≥0∞}

/-- The first equality in (4.17), using the Stokes identity (4.3) on
regular levels. No small-curvature hypothesis is needed for this limit. -/
theorem regular_tendsto
    (hStokes : ∀ t ∈ regular, 0 < t → F t = ∫⁻ x in {x | u x < t}, f x ∂ν) :
    Tendsto F (atTop ⊓ 𝓟 regular) (𝓝 (∫⁻ x, f x ∂ν)) := by
  apply ((sublevel_tendsto ν f u).mono_left inf_le_left).congr'
  exact eventually_inf_principal.mpr
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht hreg => (hStokes t hreg ht).symm)

/-- With the small-curvature estimates the final zero in (4.17) follows,
and in fact the boundary integral vanishes on every positive regular level. -/
theorem regular_zero (hf : Measurable f) (hψ : Measurable ψ) (hχ : Cutoff χ)
    (hgap : b + 1 < μ) (hband : BandEstimates (truncated ν f ψ χ) μ b)
    (hStokes : ∀ t ∈ regular, 0 < t → F t = ∫⁻ x in {x | u x < t}, f x ∂ν)
    {t : ℝ} (ht : t ∈ regular) (ht' : 0 < t) : F t = 0 := by
  rw [hStokes t ht ht']
  exact le_bot_iff.mp ((setLIntegral_le_lintegral _ _).trans_eq (mass_zero hf hψ hχ hgap hband))


end DivisorNeighborhoods.Mass
