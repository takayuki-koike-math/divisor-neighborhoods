module

public import Bridges.WeilCofinal

/-!
# The actual morphisms between the thickenings in Lemma 4.1

The power inclusion is equivalent to an ambient factorization of
closed subspaces. The induced maps act on local rings by the expected
quotient maps. Their composites are canonical.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set TopologicalSpace CategoryTheory
open scoped ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace WeilOrder
variable {R : LocRingSpC} {D : Weil.Divisor R} {x : R.space}
    {I J K : DefiningIdeal R}

theorem factors_iff (I J : DefiningIdeal R) :
    (∃! u : J.object ⟶ I.object, u ≫ I.inclusionMap = J.inclusionMap) ↔
      ∀ V, I.onOpen V ≤ J.onOpen V := by
  rw [← I.universal]
  exact ⟨fun h V s hs => (J.kernel_iff s).mp (h V s hs),
    fun h V s hs => (J.kernel_iff s).mpr (h V hs)⟩

def embed (hle : ∀ V, I.onOpen V ≤ J.onOpen V) : J.object ⟶ I.object :=
  I.lift J.inclusionMap (fun V s hs => (J.kernel_iff s).mpr (hle V hs))

theorem embed_comp (hle : ∀ V, I.onOpen V ≤ J.onOpen V) :
    embed hle ≫ I.inclusionMap = J.inclusionMap :=
  I.lift_comp _ _

theorem embed_trans (a : ∀ V, I.onOpen V ≤ J.onOpen V) (b : ∀ V, J.onOpen V ≤ K.onOpen V) :
    embed b ≫ embed a = embed (I := I) (J := K) (fun V => (a V).trans (b V)) := by
  rw [← cancel_mono I.inclusionMap,Category.assoc,embed_comp,embed_comp,embed_comp]

theorem embed_base (hle : ∀ V, I.onOpen V ≤ J.onOpen V) (p : J.base) :
    I.j ((embed hle).val.base p) = p.val := by
  exact congrArg (fun u : J.object ⟶ R => u.val.base p) (embed_comp hle)

variable {T S : LocRingSpC}

def stalkAt (u : T ⟶ R) (y : T.space) (x : R.space) (e : u.val.base y = x) :
    LocalRing R x →+* LocalRing T y := by
  subst x
  exact (u.val.stalkMap y).hom

theorem stalkAt_congr {u v : T ⟶ R} (e : u = v) (y : T.space) (x : R.space)
    (hu : u.val.base y = x) (hv : v.val.base y = x) :
    stalkAt u y x hu = stalkAt v y x hv := by
  subst v
  rfl

theorem stalkAt_comp (u : T ⟶ S) (v : S ⟶ R) (y : T.space) (s : S.space) (x : R.space)
    (hu : u.val.base y = s) (hv : v.val.base s = x) (he : (u ≫ v).val.base y = x)
    (z : LocalRing R x) :
    stalkAt (u ≫ v) y x he z = stalkAt u y s hu (stalkAt v s x hv z) := by
  subst s x
  change (u ≫ v).val.stalkMap y z = _
  rw [LocRingSpC.comp_stalk]
  rfl

variable (hle : ∀ V, I.onOpen V ≤ J.onOpen V)

def point (hle : ∀ V, I.onOpen V ≤ J.onOpen V) (p : J.base) : I.base := ⟨p.val,by
  intro htop
  apply p.property
  exact top_unique (htop ▸ (inclusion_iff _ _).mp hle p.val)⟩

theorem embed_point (p : J.base) : (embed hle).val.base p = point hle p :=
  Subtype.ext (embed_base hle p)

def pullStalk (p : J.base) :
    LocalRing I.object (point hle p) →+* LocalRing J.object p :=
  stalkAt (embed hle) p _ (embed_point hle p)

theorem pullStalk_germ (p : J.base) (z : LocalRing R p.val) :
    pullStalk hle p (I.germRestrict (point hle p) z) = J.germRestrict p z := by
  have he : (embed hle ≫ I.inclusionMap).val.base p = p.val := embed_base hle p
  have eq := stalkAt_comp (embed hle) I.inclusionMap p (point hle p) p.val
    (embed_point hle p) rfl he z
  rw [stalkAt_congr (embed_comp hle) p p.val he rfl] at eq
  exact eq.symm

theorem pullStalk_quotient (p : J.base) (z : I.Q (point hle p)) :
    pullStalk hle p (I.stalkQuotient (point hle p) z) =
      J.stalkQuotient p (Ideal.Quotient.factor ((inclusion_iff _ _).mp hle p.val) z) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact pullStalk_germ hle p a

theorem pullStalk_surjective (p : J.base) : Function.Surjective (pullStalk hle p) := by
  intro y
  obtain ⟨z,rfl⟩ := J.germRestrict_surjective p y
  exact ⟨_,pullStalk_germ hle p z⟩

variable (h : IsComplexManifold R) (hd : Weil.Effective D) (hc : IsCompact (Weil.support D))

include hd in
theorem factors_exactly (l q : ℕ) :
    (∃! u : (power (divisorIdeal h D) q).object ⟶
        (power (vanishing R (Weil.support D)) l).object,
        u ≫ (power (vanishing R (Weil.support D)) l).inclusionMap =
          (power (divisorIdeal h D) q).inclusionMap) ↔ mMax D hc * q ≤ l := by
  rw [factors_iff,exact_exponent h hd hc]

/-- The restriction from the indicated infinitesimal neighborhood to qD. -/
def toReducedPower (hd : Weil.Effective D) (hc : IsCompact (Weil.support D)) (q : ℕ) :
    (power (divisorIdeal h D) q).object ⟶
      (power (vanishing R (Weil.support D)) (mMax D hc * q)).object :=
  embed (I := power (vanishing R (Weil.support D)) (mMax D hc * q))
    (J := power (divisorIdeal h D) q) (fun V => (equation_4_6 h hd hc q V).1)

/-- Restriction further from qD to the q-th power of the reduced ideal. -/
def toDivisorPower (hd : Weil.Effective D) (q : ℕ) :
    (power (vanishing R (Weil.support D)) q).object ⟶
      (power (divisorIdeal h D) q).object :=
  embed (I := power (divisorIdeal h D) q) (J := power (vanishing R (Weil.support D)) q)
    ((powers_iff _ _ q q).mpr (fun x => right_stalk h hd x q))

theorem restriction_comp (q : ℕ) :
    toDivisorPower h hd q ≫ toReducedPower h hd hc q ≫
      (power (vanishing R (Weil.support D)) (mMax D hc * q)).inclusionMap =
      (power (vanishing R (Weil.support D)) q).inclusionMap := by
  rw [toDivisorPower,toReducedPower,embed_comp,embed_comp]

end WeilOrder
end DivisorNeighborhoods.Lecture
