module

public import Bridges.Normalized.Order
public import ANNSUeda.GaugeSystem

/-!
# The Ueda type of the curve in Theorem 1.2

Compare the supremum in v7 with the first obstruction in ANNS IV.
Only positive orders enter the supremum. The suspension gives order one
on every fiber, independently of the arithmetic of the multiplier.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Set
open ANNS.ChapterIV.SmoothCurve VersionSeven
open scoped Topology ContDiff Manifold ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

namespace SquareRetraction
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {C : Set X}
    (k : A.Pure 2) (hr : SquareRetraction A C) {m : ℕ}

include hr

/-- Failure at order m+1 bounds every positive order in the supremum. -/
theorem type_le_iff :
    letI := k.charted
    letI := k.complex ∞
    intrinsicType k C ≤ (m : ℕ∞) ↔ ¬ HasOrder C (m+1) := by
  let := k.charted
  let := k.complex ∞
  constructor
  · intro h hnext
    have hle : ((m+1 : ℕ) : ℕ∞) ≤ intrinsicType k C := by
      rw [Nat.cast_succ]
      exact le_iSup_of_le m (le_iSup_of_le (hr.intrinsic k hnext) le_rfl)
    have : m+1 ≤ m := by exact_mod_cast hle.trans h
    omega
  · intro h
    apply iSup_le
    intro n
    apply iSup_le
    intro hn
    have hnm : n+1 ≤ m := by
      by_contra! hgt
      exact h ((hr.hasOrder k (Nat.succ_pos n) hn).mono hgt)
    exact_mod_cast hnm

/-- Exact finite value, with no shift of the order. -/
theorem finite_iff_eq (hm : 0 < m) :
    letI := k.charted
    letI := k.complex ∞
    FiniteType C m ↔ intrinsicType k C = (m : ℕ∞) := by
  let := k.charted
  let := k.complex ∞
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  constructor
  · rintro ⟨_,ho,hno⟩
    refine le_antisymm ((hr.type_le_iff k).mpr hno) ?_
    rw [Nat.cast_succ]
    exact le_iSup_of_le n (le_iSup_of_le (hr.intrinsic k ho) le_rfl)
  · intro he
    refine ⟨hm,?_,(hr.type_le_iff k).mp he.le⟩
    by_contra h
    have hle := (hr.type_le_iff k).mpr h
    rw [he] at hle
    have : n+1 ≤ n := by exact_mod_cast hle
    omega

theorem infinite_iff_top :
    letI := k.charted
    letI := k.complex ∞
    InfiniteType C ↔ intrinsicType k C = ⊤ := by
  let := k.charted
  let := k.complex ∞
  constructor
  · intro h
    apply top_unique
    apply ENat.forall_natCast_le_iff_le.mp
    intro n _
    exact le_iSup_of_le n (le_iSup_of_le (hr.intrinsic k (h n)) le_self_add)
  · intro he n
    by_contra h
    have hle := (hr.type_le_iff k).mpr h
    rw [he] at hle
    exact (ENat.natCast_lt_top n).not_ge hle

/-- With the order-one system supplied by the suspension there is no
zero-type case. The finite type in ANNS is precisely the value in v7. -/
theorem finite_iff_value (h₁ : intrinsicOrder k C 1) :
    letI := k.charted
    letI := k.complex ∞
    ∀ m : ℕ, FiniteType C m ↔ intrinsicType k C = (m : ℕ∞) := by
  let := k.charted
  let := k.complex ∞
  intro m
  by_cases hm : 0 < m
  · exact hr.finite_iff_eq k hm
  obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
  constructor
  · exact fun h => (lt_irrefl 0 h.1).elim
  · intro he
    exact ((hr.type_le_iff k (m := 0)).mp he.le (hr.hasOrder k Nat.one_pos h₁)).elim

theorem finite_iff_ne_top (h₁ : intrinsicOrder k C 1) :
    letI := k.charted
    letI := k.complex ∞
    (∃ m, FiniteType C m) ↔ intrinsicType k C ≠ ⊤ := by
  let := k.charted
  let := k.complex ∞
  exact (finite_iff (hr.hasOrder k Nat.one_pos h₁)).trans (hr.infinite_iff_top k).not

/-- ANNS permits the same order-one system to be fixed at every order. -/
theorem attains_iff_order [T2Space X] {J : Type} {Ω : Set X} (hm : 0 < m) :
    letI := k.charted
    letI := k.complex ∞
    ∀ S : System C J Ω, S.Order 1 → (S.Attains m ↔ intrinsicOrder k C m) := by
  let := k.charted
  let := k.complex ∞
  intro S hS
  exact (System.attains_iff (hr.smooth k) hr.compact hS hm).trans (hr.order_iff k hm).symm

theorem system_infinite_iff [T2Space X] {J : Type} {Ω : Set X} :
    letI := k.charted
    letI := k.complex ∞
    ∀ S : System C J Ω, S.Order 1 → (S.Infinite ↔ intrinsicType k C = ⊤) := by
  let := k.charted
  let := k.complex ∞
  intro S hS
  exact (System.infinite_iff (hr.smooth k) hr.compact hS).trans (hr.infinite_iff_top k)

end SquareRetraction

end DivisorNeighborhoods.Gamma
