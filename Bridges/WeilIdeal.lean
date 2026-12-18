module

public import Bridges.WeilMultiplicity

/-!
# Powers of ideal sheaves in ANNS III.2

A section belongs to the power if it does so locally. We prove that
its stalk is the power of the stalk, and identify the sheaf of the
divisor, its powers and its radical from local equations.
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
    {U V : Opens R.space} {J K : DefiningIdeal R}

/-- The sheaf power. Membership in the power on sections is local. -/
def power (J : DefiningIdeal R) (q : ℕ) : DefiningIdeal R :=
  conditions fun x => (J.atPoint x) ^ q

theorem power_stalk (J : DefiningIdeal R) (q : ℕ) (x : R.space) :
    (power J q).atPoint x = (J.atPoint x) ^ q := by
  refine le_antisymm (condition_le _ _) ?_
  induction q with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,top_le_iff,Ideal.eq_top_iff_one]
    have hx : x ∈ (⊤ : Opens R.space) := trivial
    rw [← map_one (germAt R hx)]
    apply (power J 0).germ_mem hx
    intro y hy
    simp only [pow_zero,Ideal.one_eq_top,Submodule.mem_top]
  | succ q ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨U,hx,s,hs,rfl⟩ := ((power J q).mem_atPoint _).mp (ih ha)
    obtain ⟨V,hy,t,ht,rfl⟩ := (J.mem_atPoint _).mp hb
    let i : U ⊓ V ≤ U := inf_le_left
    let j : U ⊓ V ≤ V := inf_le_right
    have hz : x ∈ U ⊓ V := ⟨hx,hy⟩
    refine ((power J (q+1)).mem_atPoint _).mpr ⟨_,hz,
      cut (R := R) i s * cut (R := R) j t,?_,?_⟩
    · intro y h
      change _ ∈ J.atPoint y ^ (q+1)
      rw [map_mul,germ_cut,germ_cut,pow_succ]
      exact Ideal.mul_mem_mul (hs y h.1) (J.germ_mem h.2 ht)
    change germAt R hz _ = germAt R hx s * germAt R hy t
    rw [map_mul,germ_cut,germ_cut]

theorem inclusion_iff (J K : DefiningIdeal R) :
    (∀ V, J.onOpen V ≤ K.onOpen V) ↔ ∀ x, J.atPoint x ≤ K.atPoint x := by
  constructor
  · intro h x z hz
    obtain ⟨V,hx,f,hf,rfl⟩ := (J.mem_atPoint _).mp hz
    exact K.germ_mem hx (h _ hf)
  intro h V f hf
  exact (K.onOpen_iff f).mpr fun p => h p.val ((J.onOpen_iff f).mp hf p)

theorem powers_iff (J K : DefiningIdeal R) (l q : ℕ) :
    (∀ V, (power J l).onOpen V ≤ (power K q).onOpen V) ↔
      ∀ x, (J.atPoint x)^l ≤ (K.atPoint x)^q := by
  simp only [inclusion_iff,power_stalk]

variable (h : IsComplexManifold R)

/-- The sheaf of the effective divisor. The stalk formula is proved
using an actual local holomorphic representative, including at zeros. -/
def divisorIdeal (h : IsComplexManifold R) (D : Weil.Divisor R) : DefiningIdeal R :=
  conditions fun x => Ideal.span {Principal.product h D x}

theorem divisor_stalk (D : Weil.Divisor R) (x : R.space) :
    (divisorIdeal h D).atPoint x = Ideal.span {Principal.product h D x} := by
  refine le_antisymm (condition_le _ _) ?_
  obtain ⟨U,hx,f,hf⟩ := (Principal.positiveEquations h D).local_eq x
  let := ((corollary_2_5 h).2 x).2.1
  have eq : Associated (Principal.product h D x) (germAt R hx f) := hf ⟨_,hx⟩
  rw [Ideal.span_singleton_eq_span_singleton.mpr eq,Ideal.span_singleton_le_iff_mem]
  apply (divisorIdeal h D).germ_mem hx
  intro y hy
  exact Ideal.mem_span_singleton.mpr (hf ⟨_,hy⟩).dvd

theorem divisor_local (hd : Weil.Effective D) (f : DivisorEquation.Local h D U) (p : U) :
    (divisorIdeal h D).atPoint p.val = Ideal.span {germAt R p.property f.eqn} := by
  let := ((corollary_2_5 h).2 p.val).2.1
  rw [divisor_stalk]
  exact Ideal.span_singleton_eq_span_singleton.mpr (f.associated hd p)

theorem radical_eq (hd : Weil.Effective D) :
    AnalyticGeometry.radical (divisorIdeal h D) = vanishing R (Weil.support D) := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [radical_stalk,divisor_stalk,DivisorEquation.support_eq h hd,
    Principal.zeros_ideal (example_2_31_i h)]
  rfl

include h in
theorem hypersurface (hd : Weil.Effective D) : Codimension.Hypersurface R (Weil.support D) := by
  rw [DivisorEquation.support_eq h hd]
  exact Principal.zeros_hypersurface h (Principal.product_ne h D)

theorem generates_power {f : Sections R.space U} (hf : Generates J f) (q : ℕ) :
    Generates (power J q) (f ^ q) := by
  intro p
  rw [power_stalk,hf p,Ideal.span_singleton_pow,map_pow]

include h in
theorem power_coherent (hl : ∀ x : R.space, ∃ U : Opens R.space, x ∈ U ∧
    ∃ f : Sections R.space U, Generates J f) (q : ℕ) :
    (power J q).IsCoherent := by
  apply Coherence.Coherent.sub (corollary_2_5 h).1 (power J q).sub.ι
  intro x
  obtain ⟨U,hx,f,hf⟩ := hl x
  have hg := generates_power hf q
  have hm : f ^ q ∈ (power J q).onOpen U := by
    apply ((power J q).onOpen_iff _).mpr
    intro p
    rw [hg p]
    exact Ideal.subset_span (mem_singleton _)
  refine ⟨U,hx,1,fun _ => ⟨_,hm⟩,(power J q).spans_of_atPoint _ ?_⟩
  intro y hy
  rw [hg ⟨_,hy⟩,Set.range_const]

theorem divisor_coherent (hd : Weil.Effective D) (q : ℕ) :
    (power (divisorIdeal h D) q).IsCoherent := by
  apply power_coherent h
  intro x
  obtain ⟨U,hx,⟨f⟩⟩ := DivisorEquation.local_exists h hd x
  exact ⟨U,hx,f.eqn,divisor_local h hd f⟩

include h in
theorem reduced_coherent (hd : Weil.Effective D) (q : ℕ) :
    (power (vanishing R (Weil.support D)) q).IsCoherent := by
  apply power_coherent h
  intro x
  obtain ⟨U,hx,f,hf,_⟩ := exists_generator (hypersurface h hd) x
  exact ⟨U,hx,f,hf⟩

theorem power_support (J : DefiningIdeal R) {q : ℕ} (hq : 0 < q) :
    (power J q).support = J.support := by
  ext x
  simp only [DefiningIdeal.mem_support,power_stalk,ne_eq,Ideal.pow_eq_top_iff,hq.ne',or_false]

theorem divisor_support (hd : Weil.Effective D) {q : ℕ} (hq : 0 < q) :
    (power (divisorIdeal h D) q).support = Weil.support D := by
  rw [power_support _ hq,DivisorEquation.support_eq h hd]
  ext x
  rw [DefiningIdeal.mem_support,divisor_stalk,ne_eq,Ideal.span_singleton_eq_top]
  rfl

include h in
theorem reduced_support (hd : Weil.Effective D) {q : ℕ} (hq : 0 < q) :
    (power (vanishing R (Weil.support D)) q).support = Weil.support D := by
  rw [power_support _ hq]
  exact support_vanishing (hypersurface h hd).2.1

/-- Both nonreduced spaces in the restriction step of Lemma 4.1. -/
theorem thickenings (hd : Weil.Effective D) (k q : ℕ) :
    IsComplexSpace (power (vanishing R (Weil.support D)) k).object ∧
      IsComplexSpace (power (divisorIdeal h D) q).object :=
  ⟨DefiningIdeal.isComplexSpace _ h (reduced_coherent h hd k).1,
    DefiningIdeal.isComplexSpace _ h (divisor_coherent h hd q).1⟩

end WeilOrder
end DivisorNeighborhoods.Lecture
