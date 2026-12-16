module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Growth exponents and the Ueda type (v7, Theorem 1.3(2))

The filter `l` represents approach to the curve on a punctured neighborhood.
The predicate `Strict` represents smooth strict plurisubharmonicity on some
such neighborhood. A function can be defined arbitrarily outside it.
The geometric inputs are Ueda's two theorems for finite type and the
finite-type implication from Theorem 1.3(1) in the smooth surface case.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace DivisorNeighborhoods.Order

variable {α : Type*}

/-- The comparison function with growth exponent `b` for the norm `r`. -/
def power (r : α → ℝ) (b : ℝ) : α → ℝ := fun p => r p ^ (-b)

/-- An exponent belongs to the set in Theorem 1.3(2) if it is positive
and some smooth strictly plurisubharmonic function with this bound blows up. -/
def Admissible (l : Filter α) (r : α → ℝ) (Strict : (α → ℝ) → Prop) (b : ℝ) : Prop :=
  0 < b ∧ ∃ Φ, Strict Φ ∧ Tendsto Φ l atTop ∧ Φ =O[l] power r b

/-- Exponents take values in the extended nonnegative reals so that
the infimum of the empty set is infinity. -/
def exponents (l : Filter α) (r : α → ℝ) (Strict : (α → ℝ) → Prop) : Set ℝ≥0∞ :=
  ENNReal.ofReal '' {b | Admissible l r Strict b}

/-- The finite-type existence input [U, Theorem 1], using the reference norm
in place of the comparable distance. The lower estimate implies blow-up. -/
def UedaExistence (l : Filter α) (r : α → ℝ) (Strict : (α → ℝ) → Prop) (n : ℝ) : Prop :=
  ∀ b : ℝ, n < b → ∃ Φ, Strict Φ ∧ Φ =O[l] power r b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in l, c * power r b p ≤ Φ p

/-- The consequence of [U, Theorem 2] for the tested class of functions. -/
def UedaConstancy (l : Filter α) (r : α → ℝ) (Strict : (α → ℝ) → Prop) (n : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c < n → ∀ Φ, Strict Φ → Φ =o[l] power r c →
    ∃ d : ℝ, ∀ᶠ p in l, Φ p = d

variable {l : Filter α} {r Φ : α → ℝ} {Strict : (α → ℝ) → Prop} {b c n : ℝ}

/-- For `b < c` the ratio of the two inverse powers is `r^(c-b)`, which
tends to zero. This uses positivity only eventually on the punctured set. -/
theorem power_isLittleO (hr : Tendsto r l (𝓝[>] 0)) (hbc : b < c) :
    power r b =o[l] power r c := by
  have hpos : ∀ᶠ x in l, 0 < r x := hr.eventually self_mem_nhdsWithin
  apply isLittleO_of_tendsto'
  · filter_upwards [hpos] with x hx
    exact fun h => False.elim ((Real.rpow_pos_of_pos hx (-c)).ne' h)
  have h₀ : Tendsto r l (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  have hlim := ((Real.continuous_rpow_const (sub_nonneg.mpr hbc.le)).tendsto 0).comp h₀
  rw [Real.zero_rpow (sub_pos.mpr hbc).ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with x hx
  change r x ^ (c - b) = r x ^ (-b) / r x ^ (-c)
  rw [← Real.rpow_sub hx, show -b - -c = c - b by ring]

/-- The intermediate exponent in v7, lines 1404–1406. -/
theorem intermediate_exponent (hr : Tendsto r l (𝓝[>] 0)) (hbn : b < n)
    (hΦ : Φ =O[l] power r b) :
    ∃ c : ℝ, b < c ∧ c < n ∧ Φ =o[l] power r c := by
  obtain ⟨c, hbc, hcn⟩ := exists_between hbn
  exact ⟨c, hbc, hcn, hΦ.trans_isLittleO (power_isLittleO hr hbc)⟩

/-- The upper half of the finite-type infimum argument. -/
theorem admissible_of_gt (hr : Tendsto r l (𝓝[>] 0)) (hn : 0 ≤ n)
    (hupper : UedaExistence l r Strict n) (hnb : n < b) :
    Admissible l r Strict b := by
  have hb := hn.trans_lt hnb
  obtain ⟨Φ, hstrict, hbig, c, hc, hlow⟩ := hupper b hnb
  have hp : Tendsto (power r b) l atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hb)).comp hr
  exact ⟨hb, Φ, hstrict, tendsto_atTop_mono' l hlow (hp.const_mul_atTop hc), hbig⟩

/-- The lower half. Eventual constancy contradicts divergence on a nontrivial
filter, with no assertion about whether the endpoint itself is admissible. -/
theorem le_of_admissible [l.NeBot] (hr : Tendsto r l (𝓝[>] 0))
    (hlower : UedaConstancy l r Strict n) (hadm : Admissible l r Strict b) :
    n ≤ b := by
  by_contra! hbn
  obtain ⟨hb, Φ, hstrict, htop, hbig⟩ := hadm
  obtain ⟨c, hbc, hcn, hsmall⟩ := intermediate_exponent hr hbn hbig
  obtain ⟨d, hd⟩ := hlower c (hb.trans hbc) hcn Φ hstrict hsmall
  obtain ⟨p, hp, hgt⟩ := (hd.and (htop.eventually (eventually_gt_atTop d))).exists
  exact (ne_of_gt hgt) hp

/-- The finite case of Theorem 1.3(2). Right-hand convergence of
`ENNReal.ofReal` lets one take the infimum even if `n` is not attained. -/
theorem finite_type_infimum [l.NeBot] (hr : Tendsto r l (𝓝[>] 0)) (hn : 0 ≤ n)
    (hupper : UedaExistence l r Strict n) (hlower : UedaConstancy l r Strict n) :
    ENNReal.ofReal n = sInf (exponents l r Strict) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨b, hb, rfl⟩
    exact ENNReal.ofReal_le_ofReal (le_of_admissible hr hlower hb)
  · have hlim : Tendsto ENNReal.ofReal (𝓝[>] n) (𝓝 (ENNReal.ofReal n)) :=
      ENNReal.continuous_ofReal.continuousWithinAt
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact sInf_le ⟨b, admissible_of_gt hr hn hupper hb, rfl⟩

/-- The implication from part (1), specialized to smooth curves in surfaces.
Strict positivity in dimension two gives the required Levi rank. -/
def FiniteTypeCriterion (l : Filter α) (r : α → ℝ) (Strict : (α → ℝ) → Prop)
    (ueda : ℝ≥0∞) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ Φ, Strict Φ → Tendsto Φ l atTop →
    Φ =O[l] power r b → ueda ≠ ∞

/-- In infinite type even one admissible exponent would contradict part (1). -/
theorem exponents_empty_of_infinite_type {ueda : ℝ≥0∞}
    (hcrit : FiniteTypeCriterion l r Strict ueda) (htop : ueda = ∞) :
    exponents l r Strict = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨b, ⟨hb, Φ, hstrict, hlim, hbig⟩, rfl⟩
  exact hcrit b hb Φ hstrict hlim hbig htop

/-- Theorem 1.3(2), including the empty-set convention. The assumptions
on higher and lower powers are only used when the type is finite. -/
theorem growth_formula [l.NeBot] (hr : Tendsto r l (𝓝[>] 0)) (ueda : ℝ≥0∞)
    (hupper : ueda ≠ ∞ → UedaExistence l r Strict ueda.toReal)
    (hlower : ueda ≠ ∞ → UedaConstancy l r Strict ueda.toReal)
    (hcrit : FiniteTypeCriterion l r Strict ueda) :
    ueda = sInf (exponents l r Strict) := by
  by_cases htop : ueda = ∞
  · rw [exponents_empty_of_infinite_type hcrit htop, sInf_empty]
    exact htop
  · exact (ENNReal.ofReal_toReal htop).symm.trans
      (finite_type_infimum hr ENNReal.toReal_nonneg (hupper htop) (hlower htop))

section ChangeOfNorm

variable {d : α → ℝ}

/-- A lower bound for one positive norm by another yields the reverse
big-O comparison of their negative powers (v7, lines 335–337, 1400). -/
theorem power_isBigO_of_bound (hb : 0 ≤ b) (hd : ∀ᶠ x in l, 0 < d x)
    (hbound : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * d x ≤ r x) :
    power r b =O[l] power d b := by
  obtain ⟨a, ha, h⟩ := hbound
  refine isBigO_iff.mpr ⟨a ^ (-b), ?_⟩
  filter_upwards [hd, h] with x hdx hx
  have hpos := mul_pos ha hdx
  have hi := Real.rpow_le_rpow_of_nonpos hpos hx (neg_nonpos.mpr hb)
  rw [Real.mul_rpow ha.le hdx.le] at hi
  simp only [power, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hdx (-b)),
    abs_of_pos (Real.rpow_pos_of_pos (hpos.trans_le hx) (-b))]
  exact hi

/-- The admissible exponents are invariant under two-sided comparability
of a reference norm and a distance. -/
theorem exponents_eq_of_comparable (Strict : (α → ℝ) → Prop)
    (hr : ∀ᶠ x in l, 0 < r x) (hd : ∀ᶠ x in l, 0 < d x)
    (h₁ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * d x ≤ r x)
    (h₂ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * r x ≤ d x) :
    exponents l r Strict = exponents l d Strict := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, ⟨hb, Φ, hs, ht, hO⟩, rfl⟩
    exact ⟨b, ⟨hb, Φ, hs, ht, hO.trans (power_isBigO_of_bound hb.le hd h₁)⟩, rfl⟩
  · rintro _ ⟨b, ⟨hb, Φ, hs, ht, hO⟩, rfl⟩
    exact ⟨b, ⟨hb, Φ, hs, ht, hO.trans (power_isBigO_of_bound hb.le hr h₂)⟩, rfl⟩

/-- Theorem 1.3(2) using Ueda's estimates in the distance `d` and the
finite-type criterion in the section norm `r`. -/
theorem growth_formula_of_comparable [l.NeBot] (ueda : ℝ≥0∞)
    (hr : ∀ᶠ x in l, 0 < r x) (hd : Tendsto d l (𝓝[>] 0))
    (h₁ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * d x ≤ r x)
    (h₂ : ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in l, a * r x ≤ d x)
    (hupper : ueda ≠ ∞ → UedaExistence l d Strict ueda.toReal)
    (hlower : ueda ≠ ∞ → UedaConstancy l d Strict ueda.toReal)
    (hcrit : FiniteTypeCriterion l r Strict ueda) :
    ueda = sInf (exponents l r Strict) := by
  have hpos : ∀ᶠ x in l, 0 < d x := hd.eventually self_mem_nhdsWithin
  rw [exponents_eq_of_comparable Strict hr hpos h₁ h₂]
  apply growth_formula hd ueda hupper hlower
  intro b hb Φ hs ht hO
  exact hcrit b hb Φ hs ht (hO.trans (power_isBigO_of_bound hb.le hr h₂))

end ChangeOfNorm

end DivisorNeighborhoods.Order
