module

public import Bridges.WeilIdeal

/-!
# The two sheaf inclusions of v7 (4.6)

Pass from local multiplicities to the inclusions used to restrict the
chosen generating section in the proof of Lemma 4.1.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set TopologicalSpace
open scoped ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace WeilOrder
variable {R : LocRingSpC} {D : Weil.Divisor R} {x : R.space}
    {t p : LocalRing R x} {q l : ℕ} (h : IsComplexManifold R)
    (hd : Weil.Effective D) (hc : IsCompact (Weil.support D))

include hd in
theorem reduced_radical (x : R.space) :
    (vanishing R (Weil.support D)).atPoint x = (Ideal.span {Principal.product h D x}).radical := by
  rw [← radical_eq h hd,radical_stalk,divisor_stalk]

include h hd in
theorem reduced_order (ht : (vanishing R (Weil.support D)).atPoint x = Ideal.span {t})
    (hp : Prime p) (ha : p ∣ Principal.product h D x) :
    emultiplicity p t = 1 := by
  apply Along.emult_one (Along.generator_squarefree (hypersurface h hd) ht) hp
  have hm : t ∈ (Ideal.span {Principal.product h D x}).radical := by
    rw [← reduced_radical h hd,ht]
    exact Ideal.subset_span (mem_singleton _)
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hm
  exact hp.dvd_of_dvd_pow (ha.trans (Ideal.mem_span_singleton.mp hk))

include hd hc in
theorem left_stalk (x : R.space) (q : ℕ) :
    (vanishing R (Weil.support D)).atPoint x ^ (mMax D hc * q) ≤
      (divisorIdeal h D).atPoint x ^ q := by
  obtain ⟨_,hdom,hufd⟩ := (corollary_2_5 h).2 x
  obtain ⟨t,_,ht⟩ := Branches.principal (hypersurface h hd) x
  rw [ht,divisor_stalk,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton]
  have hn : Principal.product h D x ≠ 0 := Principal.product_ne h D x
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero q hn)).mpr
  intro p hp
  rw [emultiplicity_pow hp,emultiplicity_pow hp]
  by_cases ha : p ∣ Principal.product h D x
  · obtain ⟨P,_,_,he⟩ := prime_component h hp ha
    rw [he,reduced_order h hd ht hp ha,mul_one,mul_comm (mMax D hc)]
    exact_mod_cast Nat.mul_le_mul_left q (coeff_le hc P)
  rw [emultiplicity_eq_zero.mpr ha,mul_zero]
  exact bot_le

include hd in
theorem right_stalk (x : R.space) (q : ℕ) :
    (divisorIdeal h D).atPoint x ^ q ≤ (vanishing R (Weil.support D)).atPoint x ^ q := by
  rw [divisor_stalk,reduced_radical h hd]
  exact pow_le_pow_left' Ideal.le_radical q

include hd in
/-- v7 (4.6) on every open set of the ambient complex manifold. -/
theorem equation_4_6 (q : ℕ) (V : Opens R.space) :
    (power (vanishing R (Weil.support D)) (mMax D hc * q)).onOpen V ≤
      (power (divisorIdeal h D) q).onOpen V ∧
    (power (divisorIdeal h D) q).onOpen V ≤
      (power (vanishing R (Weil.support D)) q).onOpen V :=
  ⟨(powers_iff _ _ (mMax D hc * q) q).mpr (fun x => left_stalk h hd hc x q) V,
    (powers_iff _ _ q q).mpr (fun x => right_stalk h hd x q) V⟩

end WeilOrder
end DivisorNeighborhoods.Lecture
