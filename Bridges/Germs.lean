module

public import DivisorNeighborhoods.Frames
public import ANNS.ChapterIII.GermFactorization
public import ANNS.ChapterIII.VanishingIdeal
public import Oka.Nullstellensatz
public import Mathlib.RingTheory.Radical.Basic

/-!
# Divisor ideals at a holomorphic stalk (v7, Lemma 4.1)

The reduced ideal is the actual stalk of the vanishing sheaf from ANNS
III.1.38, transported to Oka's ring of convergent germs. The analytic
Nullstellensatz identifies it with the radical of a local equation. The
factorization theorem ANNS III.1.33 then identifies the multiplicities
and the reduced product without a smoothness assumption on the support.

All assertions are local at p. A bound valid simultaneously across
multiple charts is a separate input.
-/

@[expose] public section
noncomputable section

open TopologicalSpace Filter UniqueFactorizationMonoid
open scoped Topology Classical
open Oka (HolGerm germAt)
open ANNS.ChapterIII.Vanishing (idealAt mem_idealAt_iff)

namespace DivisorNeighborhoods.Germs

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Ω : Opens E} {p : Ω} {S : Set E} {w : E → ℂ}

/-- Principal ideal of a local equation, retaining all multiplicities. -/
def principal (a : HolGerm E) : Ideal (HolGerm E) := Ideal.span {a}

/-- In an ambient chart only the germ of the zero set matters. -/
theorem reduced_eq_radical (hw : AnalyticAt ℂ w p.val)
    (hS : ∀ᶠ z in 𝓝 p.val, z ∈ S ↔ w z = 0) :
    idealAt S p = (principal (germAt w p.val hw)).radical := by
  have hmem (v : E → ℂ) (hv : AnalyticAt ℂ v p.val) :
      germAt v p.val hv ∈ (principal (germAt w p.val hw)).radical ↔
        ∀ᶠ z in 𝓝 p.val, w z = 0 → v z = 0 := by
    simpa only [Oka.Nullstellensatz.equations, Set.range_const, principal,
      forall_const] using
      Oka.Nullstellensatz.radical_iff (fun _ : Unit => w) (fun _ => hw) hv
  apply Ideal.ext
  intro a
  rw [mem_idealAt_iff]
  constructor
  · rintro ⟨v, hv, rfl, hz⟩
    exact (hmem v hv).mpr ((hS.and hz).mono fun _ h hzero => h.2 (h.1.mpr hzero))
  · obtain ⟨v, hv, rfl⟩ := Oka.exists_germAt_representative a p.val
    intro hm
    exact ⟨v, hv, rfl, (hS.and ((hmem v hv).mp hm)).mono fun _ h hs => h.2 (h.1.mp hs)⟩

/- The choices here are local to this file. Multiplying an equation by a
unit does not change the normalized factors. -/
local instance uniqueFactors : UniqueFactorizationMonoid (HolGerm E) :=
  ANNS.ChapterIII.Weierstrass.theorem_1_33 E

local instance normalization : StrongNormalizationMonoid (HolGerm E) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

/-- One normalized representative of each irreducible divisor germ. -/
def branches (a : HolGerm E) : Finset (HolGerm E) := primeFactors a

/-- Order of a branch in the local equation. -/
def multiplicity (a r : HolGerm E) : ℕ := (normalizedFactors a).count r

theorem branch_prime {a r : HolGerm E} (hr : r ∈ branches a) : Prime r :=
  prime_of_normalized_factor r (mem_primeFactors.mp hr)

theorem multiplicity_pos {a r : HolGerm E} (hr : r ∈ branches a) : 0 < multiplicity a r :=
  Multiset.count_pos.mpr (mem_primeFactors.mp hr)

theorem branches_associated {a a' : HolGerm E} (h : Associated a a') :
    branches a = branches a' := h.primeFactors_eq

theorem multiplicity_associated {a a' : HolGerm E} (h : Associated a a') :
    multiplicity a = multiplicity a' := by
  funext r
  unfold multiplicity
  rw [h.normalizedFactors_eq]

/-- The ideal of D is the product of its prime branch ideals with powers. -/
theorem divisor_eq_product {a : HolGerm E} (ha : a ≠ 0) :
    principal a = ∏ r ∈ branches a, principal r ^ multiplicity a r := by
  unfold principal multiplicity branches
  simp_rw [Ideal.span_singleton_pow]
  rw [Ideal.prod_span_singleton, Ideal.span_singleton_eq_span_singleton,
    ← toFinset_normalizedFactors, ← Finset.prod_multiset_count]
  exact (prod_normalizedFactors ha).symm

/-- Removing multiplicities gives exactly the radical. -/
theorem radical_eq_product {a : HolGerm E} (ha : a ≠ 0) :
    (principal a).radical = ∏ r ∈ branches a, principal r := by
  unfold principal branches
  rw [Ideal.prod_span_singleton]
  apply Ideal.ext
  intro x
  rw [Ideal.mem_radical_iff, Ideal.mem_span_singleton]
  simp only [Ideal.mem_span_singleton]
  exact exists_dvd_pow_iff_radical_dvd ha

/-- The analytic vanishing ideal is the product with each branch taken once. -/
theorem reduced_eq_product (hw : AnalyticAt ℂ w p.val)
    (hS : ∀ᶠ z in 𝓝 p.val, z ∈ S ↔ w z = 0)
    (hne : germAt w p.val hw ≠ 0) :
    idealAt S p = ∏ r ∈ branches (germAt w p.val hw), principal r :=
  (reduced_eq_radical hw hS).trans (radical_eq_product hne)

/-- The bound is positive even for a unit (no local branches). -/
def maxMultiplicity (a : HolGerm E) : ℕ := max 1 ((branches a).sup (multiplicity a))

theorem maxMultiplicity_pos (a : HolGerm E) : 0 < maxMultiplicity a :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem le_maxMultiplicity {a r : HolGerm E} (hr : r ∈ branches a) :
    multiplicity a r ≤ maxMultiplicity a :=
  (Finset.le_sup (f := multiplicity a) hr).trans (le_max_right _ _)

/-- Equation (4.6) for the vanishing sheaf and the actual divisor equation.
The only bound concerns the multiplicities calculated in the germ ring. -/
theorem cofinal (hw : AnalyticAt ℂ w p.val)
    (hS : ∀ᶠ z in 𝓝 p.val, z ∈ S ↔ w z = 0)
    (hne : germAt w p.val hw ≠ 0) {m : ℕ}
    (hm : maxMultiplicity (germAt w p.val hw) ≤ m) (q : ℕ) :
    idealAt S p ^ (m * q) ≤ principal (germAt w p.val hw) ^ q ∧
    principal (germAt w p.val hw) ^ q ≤ idealAt S p ^ q := by
  rw [reduced_eq_product hw hS hne, divisor_eq_product hne]
  exact Ideals.cofinal_powers _ _ _ m q
    (fun _ hr => ⟨multiplicity_pos hr, (le_maxMultiplicity hr).trans hm⟩)

end DivisorNeighborhoods.Germs
