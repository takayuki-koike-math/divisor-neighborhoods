module

public import Bridges.LectureStalk
public import Bridges.LectureGrowth

/-!
# The exact component bound in equation (4.6)

The coefficient of an irreducible component of D is the order at each
local prime lying on it. ANNS III.2 computes this order even at a point
where an irreducible component has more than one analytic branch.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda
open scoped Topology Manifold ContDiff ENat nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

namespace WeilOrder
variable {R : LocRingSpC} {D : Weil.Divisor R} {x : R.space}
    {P : Weil.Component R} {p : LocalRing R x}

/-- All components with nonzero coefficient, using compactness of the support. -/
def components (D : Weil.Divisor R) (hc : IsCompact (Weil.support D)) : Finset (Weil.Component R) :=
  (Weil.on_compact D hc).toFinset

theorem mem_components (hc : IsCompact (Weil.support D)) :
    P ∈ components D hc ↔ D.val P ≠ 0 := by
  rw [components,Set.Finite.mem_toFinset]
  refine ⟨fun h => h.1,fun hp => ?_⟩
  obtain ⟨z,hz⟩ := Weil.Component.nonempty P
  exact ⟨hp,z,hz,P,hp,hz⟩

/-- The maximum of the multiplicities in D, with value 0 for the zero divisor. -/
def mMax (D : Weil.Divisor R) (hc : IsCompact (Weil.support D)) : ℕ :=
  (components D hc).sup fun Q => (D.val Q).toNat

theorem coeff_le (hc : IsCompact (Weil.support D)) (P : Weil.Component R) :
    (D.val P).toNat ≤ mMax D hc := by
  by_cases he : D.val P = 0
  · simp [he]
  exact Finset.le_sup (f := fun Q => (D.val Q).toNat) ((mem_components hc).mpr he)

theorem attained (hc : IsCompact (Weil.support D)) (hne : D ≠ 0) :
    ∃ P : Weil.Component R, D.val P ≠ 0 ∧ mMax D hc = (D.val P).toNat := by
  obtain ⟨_,Q,hQ,_⟩ := Set.ne_empty_iff_nonempty.mp (mt (Weil.support_empty D).mp hne)
  obtain ⟨P,hP,he⟩ := Finset.exists_mem_eq_sup (components D hc)
    ⟨Q,(mem_components hc).mpr hQ⟩ (fun Q => (D.val Q).toNat)
  exact ⟨P,(mem_components hc).mp hP,he⟩

theorem positive (hd : Weil.Effective D) (hc : IsCompact (Weil.support D)) (hne : D ≠ 0) :
    0 < mMax D hc := by
  obtain ⟨P,hP,he⟩ := attained hc hne
  rw [he]
  have := hd P
  omega

theorem prime_component (h : IsComplexManifold R) (hp : Prime p)
    (ha : p ∣ Principal.product h D x) :
    ∃ P ∈ Principal.active D x, Principal.LiesOn P p ∧
      emultiplicity p (Principal.product h D x) = (D.val P).toNat := by
  unfold Principal.product at ha
  obtain ⟨P,hP,hd⟩ := hp.exists_mem_finset_dvd ha
  have hl := (Principal.lies_iff h P p).mpr (hp.dvd_of_dvd_pow hd)
  exact ⟨P,hP,hl,Principal.local_product_order h D hp hl⟩

open UniqueFactorizationMonoid
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

attribute [local instance] Germs.uniqueFactors Germs.normalization

theorem branch_order {a r : Oka.HolGerm E} (ha : a ≠ 0) (hr : r ∈ Germs.branches a) :
    emultiplicity r a = (Germs.multiplicity a r : ℕ∞) := by
  rw [emultiplicity_eq_count_normalizedFactors (Germs.branch_prime hr).irreducible ha,
    normalize_normalized_factor _ (mem_primeFactors.mp hr)]
  rfl

/-- A local branch has precisely the Weil coefficient of its component. -/
theorem branch_component (h : IsComplexManifold R)
    (e : LocalRing R x ≃+* Oka.HolGerm E) {f : LocalRing R x}
    (hf : Associated (Principal.product h D x) f)
    {r : Oka.HolGerm E} (hr : r ∈ Germs.branches (e f)) :
    ∃ P ∈ Principal.active D x, Principal.LiesOn P (e.symm r) ∧
      Germs.multiplicity (e f) r = (D.val P).toNat := by
  have ha : e f ≠ 0 := (map_ne_zero_iff e e.injective).mpr
    (hf.ne_zero_iff.mp (Principal.product_ne h D x))
  have hp := (MulEquiv.prime_iff e.symm).mpr (Germs.branch_prime hr)
  have hd := map_dvd e.symm ((dvd_pow_self _ (Germs.multiplicity_pos hr).ne').trans
    (Germs.power_dvd ha hr))
  rw [RingEquiv.symm_apply_apply] at hd
  obtain ⟨P,hP,hl,he⟩ := prime_component h hp (hd.trans hf.symm.dvd)
  refine ⟨P,hP,hl,Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [← branch_order ha hr,← he,emultiplicity_eq_of_associated_right hf,
    ← emultiplicity_map_eq e (a := e.symm r) (b := f),RingEquiv.apply_symm_apply]

theorem bound (h : IsComplexManifold R) (hd : Weil.Effective D)
    (hc : IsCompact (Weil.support D)) (hne : D ≠ 0)
    (e : LocalRing R x ≃+* Oka.HolGerm E) {f : LocalRing R x}
    (hf : Associated (Principal.product h D x) f) :
    e f ≠ 0 ∧ Germs.maxMultiplicity (e f) ≤ mMax D hc := by
  refine ⟨(map_ne_zero_iff e e.injective).mpr (hf.ne_zero_iff.mp (Principal.product_ne h D x)),
    max_le (positive hd hc hne) (Finset.sup_le ?_)⟩
  intro r hr
  obtain ⟨P,_,_,he⟩ := branch_component h e hf hr
  exact he.trans_le (coeff_le hc P)

end WeilOrder
end DivisorNeighborhoods.Lecture
