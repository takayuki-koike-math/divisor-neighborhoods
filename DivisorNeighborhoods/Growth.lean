module

public import DivisorNeighborhoods.Trace
public import DivisorNeighborhoods.MassIntegrals
public import DivisorNeighborhoods.Frames
public import DivisorNeighborhoods.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# From mass to rank and boundary flatness (v7, §4)

Only continuity of the full density is needed, so no smooth choice of
diagonalizing frames is required. The measure has full support.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

namespace DivisorNeighborhoods.Growth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex rank in a diagonalizing frame. -/
def leviRank (x : ι → ℝ) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

/-- Two nonzero eigenvalues force strict positivity under semipositivity. -/
theorem wedge_pos {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hr : 1 < leviRank x) :
    0 < Trace.wedgeCoefficient x := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hr
  have hi' := (hx i).lt_of_ne (Finset.mem_filter.mp hi).2.symm
  have hj' := (hx j).lt_of_ne (Finset.mem_filter.mp hj).2.symm
  have hn (k l : ι) : 0 ≤ if k = l then (0 : ℝ) else x k * x l := by
    split
    · exact le_rfl
    · exact mul_nonneg (hx k) (hx l)
  apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg (fun l _ => hn k l))
  refine ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun l _ => hn i l) ?_⟩
  exact ⟨j, Finset.mem_univ j, by rw [ite_eq_right hij]; exact mul_pos hi' hj'⟩

/-- Section 4 uses ω^(n−2) without the denominator from (2.2). -/
def density (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.factorial (Fintype.card ι - 2) : ℝ) * Trace.wedgeCoefficient x)

theorem rank_le_one_of_zero {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hz : density x = 0) :
    leviRank x ≤ 1 := by
  by_contra! h
  have hfac : 0 < (Nat.factorial (Fintype.card ι - 2) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  exact (ENNReal.ofReal_pos.mpr (mul_pos hfac (wedge_pos hx h))).ne' hz

section Bulk

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [Measure.IsOpenPosMeasure ν] {b : ℝ}
    {L : X → ι → ℝ}

/-- Inputs from the metric and two integrations by parts for one order. -/
def HasEstimates (ν : Measure X) (L : X → ι → ℝ) (μ : ℕ) (b : ℝ) : Prop :=
  ∃ (ψ : X → ℝ) (χ : ℝ → ℝ), Measurable ψ ∧ Mass.Cutoff χ ∧
    Mass.BandEstimates (Mass.truncated ν (density ∘ L) ψ χ) μ b

/-- The first assertion of Corollary 4.3 for the modified potential u. -/
theorem rank_bound (hpos : ∀ p i, 0 ≤ L p i)
    (hc : Continuous (density ∘ L)) {μ : ℕ} (hg : b + 1 < (μ : ℝ))
    (he : HasEstimates ν L μ b) (p : X) : leviRank (L p) ≤ 1 := by
  obtain ⟨ψ, χ, hψ, hχ, hs⟩ := he
  have hz := Mass.density_zero hc hψ hχ hg hs
  exact rank_le_one_of_zero (hpos p) (congrFun hz p)

omit [Measure.IsOpenPosMeasure ν] in
/-- Boundary argument in Corollary 4.3. The oriented surface density
is a positive factor times the tangential Levi trace. The use of Stokes
here is essential: ambient rank ≤ 1 would not imply the conclusion. -/
theorem tangential_zero {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {σ : Measure Y} [Measure.IsOpenPosMeasure σ]
    {κ : Type*} [Fintype κ] (e : Y → κ → ℝ) (w : Y → ℝ)
    (he : ∀ y i, 0 ≤ e y i) (hw : ∀ y, 0 < w y)
    (hct : Continuous (fun y => ENNReal.ofReal (w y * ∑ i, e y i)))
    (hc : Continuous (density ∘ L)) {μ : ℕ} (hg : b + 1 < (μ : ℝ))
    (hest : HasEstimates ν L μ b) (u : X → ℝ) (t : ℝ)
    (hstokes : (∫⁻ y, ENNReal.ofReal (w y * ∑ i, e y i) ∂σ) =
      ∫⁻ x in {p | u p < t}, density (L x) ∂ν) :
    ∀ y i, e y i = 0 := by
  obtain ⟨ψ, χ, hψ, hχ, hs⟩ := hest
  have hzero := Mass.mass_zero hc.measurable hψ hχ hg hs
  have htotal : (∫⁻ y, ENNReal.ofReal (w y * ∑ i, e y i) ∂σ) = 0 :=
    le_bot_iff.mp (hstokes.le.trans ((setLIntegral_le_lintegral _ _).trans_eq hzero))
  have hae := (lintegral_eq_zero_iff hct.measurable).mp htotal
  have hall := Measure.eq_of_ae_eq hae hct continuous_const
  intro y i
  have hsum : ∑ j, e y j ≤ 0 := by
    by_contra! hp
    exact (ENNReal.ofReal_pos.mpr (mul_pos (hw y) hp)).ne' (congrFun hall y)
  exact le_antisymm
    ((Finset.single_le_sum (fun j _ => he y j) (Finset.mem_univ i)).trans hsum) (he y i)

end Bulk

section Criterion

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    {b : ℝ} {l : Filter X} {r u : X → ℝ} {L : X → ι → ℝ}

/-- The remaining geometric input at order μ. The metric determines ψ.
The filter l describes approach to Y. The values of ψ on the band go to
infinity uniformly away from the outer boundary. BandData specifies signed
integral identities and pointwise estimates, without a mass bound. -/
structure MetricInput (ν : Measure X) (l : Filter X) (r u : X → ℝ)
    (L : X → ι → ℝ) (μ : ℕ) where
  ψ : X → ℝ
  χ : ℝ → ℝ
  meas : Measurable ψ
  cutoff : Mass.Cutoff χ
  a : ℝ
  C : ℝ
  apos : 0 < a
  Cnonneg : 0 ≤ C
  approach : ∀ S ∈ l, ∀ᶠ s in atTop, Mass.band ψ s ⊆ S
  comparison : ∀ᶠ x in l, 0 ≤ r x ∧ Real.exp (-(ψ x)) ≤ a * (r x) ^ 2
  data : ∀ᶠ s in atTop, Nonempty (Mass.BandData ν u ψ
    (Mass.truncated ν (density ∘ L) ψ χ s) C μ s)

omit [Measure.IsOpenPosMeasure ν] [TopologicalSpace X] [OpensMeasurableSpace X] in
/-- Transfer the power bound on the potential to the moving bands. -/
theorem MetricInput.estimates {μ : ℕ} (h : MetricInput ν l r u L μ)
    (hb : 0 < b) (hu : ∀ᶠ x in l, 0 ≤ u x) (hg : u =O[l] Order.power r b) :
    HasEstimates ν L μ b := by
  obtain ⟨B, hB, hpow⟩ := hg.exists_pos
  refine ⟨h.ψ, h.χ, h.meas, h.cutoff, Mass.BandEstimates.of_power_growth (r := r)
    h.apos hB.le hb.le h.Cnonneg ?_ h.data⟩
  have hset := h.approach _ (h.comparison.and (hu.and hpow.bound))
  filter_upwards [hset] with s hs
  intro x hx
  obtain ⟨⟨hr, hc⟩, hv, hbig⟩ := hs hx
  refine ⟨hr, hc, hv, ?_⟩
  simpa only [Order.power, Real.norm_eq_abs, abs_of_nonneg hv,
    abs_of_nonneg (Real.rpow_nonneg hr (-b))] using hbig

variable {m : ℕ} {β : Type*} (cover : β → Frames.Cover m)

/-- Infinite type with a choice of chart refinement and units made anew
at each order. In particular no compatible formal power series is assumed. -/
def InfiniteType : Prop := ∀ k : ℕ, ∃ i, Frames.OnReducedOrder (cover i) k

/-- Theorem 1.3(1) in the cover and spectral model. Only one point
of rank at least two for the modified potential is needed. The input
`realize` is the geometric construction in Lemmas 4.1 and 4.2. -/
theorem finite_type (hm : 0 < m) (hb : 0 < b) (hu : ∀ᶠ x in l, 0 ≤ u x)
    (hg : u =O[l] Order.power r b)
    (hp : ∀ x i, 0 ≤ L x i) (hc : Continuous (density ∘ L))
    (hr : ∃ x, 1 < leviRank (L x))
    (realize : ∀ μ : ℕ, 0 < μ → ∀ i, Frames.OnDivisorPower (cover i) (2 * μ + 1) →
      Nonempty (MetricInput ν l r u L μ)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ i, ¬ Frames.OnReducedOrder (cover i) k := by
  obtain ⟨μ, hμ⟩ := exists_nat_gt (b + 1)
  have hμ' : 0 < μ := by exact_mod_cast (show (0 : ℝ) < μ by linarith)
  have hk : 1 ≤ Ideals.orderFor m μ := by
    have hmul := Nat.mul_le_mul_right (2 * μ + 1) (show 1 ≤ m from hm)
    rw [one_mul] at hmul
    rw [Ideals.orderFor]
    omega
  refine ⟨_, hk, fun i hi => ?_⟩
  obtain ⟨metric⟩ := realize μ hμ' i (Frames.restrict _ hm μ hi)
  obtain ⟨p, htwo⟩ := hr
  exact htwo.not_ge (rank_bound hp hc hμ (metric.estimates hb hu hg) p)

omit [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] in
/-- For the modification in §4, the affine tail agrees with Φ up to
a nonnegative constant near Y. This transfers blow-up and big-O. -/
theorem affine_tail {Φ : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (ht : Tendsto Φ l atTop)
    (he : ∀ᶠ p in l, u p = Φ p - c) (hg : Φ =O[l] Order.power r b) :
    Tendsto u l atTop ∧ (∀ᶠ p in l, 0 ≤ u p) ∧ u =O[l] Order.power r b := by
  have hlim : Tendsto u l atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [he, ht.eventually (eventually_ge_atTop (a + c))] with p heq hp
    exact heq.symm ▸ (le_sub_iff_add_le.mpr hp : a ≤ Φ p - c)
  refine ⟨hlim, hlim.eventually (eventually_ge_atTop 0), ?_⟩
  apply IsBigO.trans _ hg
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [he, ht.eventually (eventually_ge_atTop c)] with x h hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, h, abs_of_nonneg (sub_nonneg.mpr hx),
    abs_of_nonneg (hc.trans hx)]
  exact sub_le_self _ hc

/-- Geometric data from one admissible potential. The ambient index is
Fin 2 for the surface case. Strict positivity is tested on the original
potential's affine tail. The estimates refer to the modified potential. -/
structure SurfaceInput (ν : Measure X) (l : Filter X) (r Φ : X → ℝ)
    (cover : β → Frames.Cover m) where
  u : X → ℝ
  c : ℝ
  hc : 0 ≤ c
  tail_eq : ∀ᶠ x in l, u x = Φ x - c
  L : X → Fin 2 → ℝ
  psh : ∀ x i, 0 ≤ L x i
  strict : ∀ᶠ x in l, ∀ i, 0 < L x i
  continuous : Continuous (density ∘ L)
  realize : ∀ μ : ℕ, 0 < μ → ∀ i, Frames.OnDivisorPower (cover i) (2 * μ + 1) →
    Nonempty (MetricInput ν l r u L μ)

/-- Theorem 1.3(1) specialized to the criterion needed in part (2).
The finite-order witnesses are independent, including the cover index. -/
theorem surface_criterion [l.NeBot] {Strict : (X → ℝ) → Prop} {ueda : ℝ≥0∞}
    (hm : 0 < m) (hinf : ueda = ∞ → InfiniteType cover)
    (geom : ∀ Φ, Strict Φ → Tendsto Φ l atTop →
      Nonempty (SurfaceInput ν l r Φ cover)) :
    Order.FiniteTypeCriterion l r Strict ueda := by
  intro b hb Φ hs ht hbig htop
  obtain ⟨data⟩ := geom Φ hs ht
  obtain ⟨_, hu, hg⟩ := affine_tail data.hc ht data.tail_eq hbig
  obtain ⟨p, hp⟩ := data.strict.exists
  have hr : 1 < leviRank (data.L p) := by
    apply Finset.one_lt_card.mpr
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp 0).ne'⟩,
      1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp 1).ne'⟩, by decide⟩
  obtain ⟨k, _, hno⟩ := finite_type cover hm hb hu hg data.psh data.continuous
    ⟨p, hr⟩ data.realize
  obtain ⟨i, hi⟩ := hinf htop k
  exact hno i hi

/-- The growth formula with the infinite-type case supplied by the
mass argument and with the finite-type case supplied by Ueda's two
growth results. The infimum need not be attained. -/
theorem type_eq_infimum [l.NeBot] {Strict : (X → ℝ) → Prop}
    {d : X → ℝ} (ueda : ℝ≥0∞) (hm : 0 < m) (hinf : ueda = ∞ → InfiniteType cover)
    (hr : ∀ᶠ x in l, 0 < r x) (hd : Tendsto d l (𝓝[>] 0))
    (h₁ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * d x ≤ r x)
    (h₂ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * r x ≤ d x)
    (hupper : ueda ≠ ∞ → Order.UedaExistence l d Strict ueda.toReal)
    (hlower : ueda ≠ ∞ → Order.UedaConstancy l d Strict ueda.toReal)
    (geom : ∀ Φ, Strict Φ → Tendsto Φ l atTop →
      Nonempty (SurfaceInput ν l r Φ cover)) :
    ueda = sInf (Order.exponents l r Strict) :=
  Order.growth_formula_of_comparable ueda hr hd h₁ h₂ hupper hlower
    (surface_criterion cover hm hinf geom)

end Criterion
end DivisorNeighborhoods.Growth
