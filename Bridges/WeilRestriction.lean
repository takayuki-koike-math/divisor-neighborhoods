module

public import Bridges.WeilThickening

/-!
# Restriction of sections between closed subspaces

For I ⊆ J the embedding defined by J into the one defined by I
acts on sections represented by local quotient classes. We check its
agreement with the morphism of locally ringed spaces.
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
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 240000

namespace WeilOrder
variable {R : LocRingSpC} {D : Weil.Divisor R} {x : R.space}
    {I J K : DefiningIdeal R} {U V : Opens R.space}


/-- Pullback of sections of the structure sheaf, on ambient opens. -/
def pull (hle : ∀ V, I.onOpen V ≤ J.onOpen V) (U : Opens R.space) :
    I.ring (I.pre U) →+* J.ring (J.pre U) := by
  refine {
    toFun := fun s => ⟨fun p => Ideal.Quotient.factor
      ((inclusion_iff _ _).mp hle p.val.val) (s.val ⟨point hle p.val,p.property⟩),?_⟩
    map_one' := Subtype.ext (funext fun _ => map_one _)
    map_zero' := Subtype.ext (funext fun _ => map_zero _)
    map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
    map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _) }
  intro p
  obtain ⟨V,i,hx,t,ht⟩ := I.section_lift (U := U) (x := p.val.val) s p.property
  refine ⟨J.pre V,hx,homOfLE (fun _ hy => i hy),V,le_rfl,t,?_⟩
  intro z
  exact congrArg (Ideal.Quotient.factor ((inclusion_iff _ _).mp hle z.val.val))
    (ht ⟨point hle z.val,z.property⟩)

theorem pull_trans (a : ∀ V, I.onOpen V ≤ J.onOpen V) (b : ∀ V, J.onOpen V ≤ K.onOpen V)
    (s : I.ring (I.pre U)) :
    pull b U (pull a U s) = pull (I := I) (J := K) (fun V => (a V).trans (b V)) U s := by
  apply Subtype.ext
  funext p
  exact Ideal.Quotient.factor_comp_apply ((inclusion_iff _ _).mp a p.val.val)
    ((inclusion_iff _ _).mp b p.val.val) (s.val ⟨point a (point b p.val),p.property⟩)

variable (hle : ∀ V, I.onOpen V ≤ J.onOpen V)

theorem pull_ambient (s : Sections R.space U) :
    pull hle U (I.restriction U s) = J.restriction U s := rfl

theorem pull_open (i : V ≤ U) (s : I.ring (I.pre U)) :
    J.restrict (homOfLE (fun _ hx => i hx)) (pull hle U s) =
      pull hle V (I.restrict (homOfLE (fun _ hx => i hx)) s) := rfl

theorem germ_section (J : DefiningIdeal R) (s : J.ring (J.pre U)) (p : J.pre U) :
    germAt J.object (U := J.pre U) (x := p.val) p.property s =
      J.stalkQuotient p.val (s.val p) := by
  obtain ⟨V,i,hx,t,ht⟩ := J.section_lift (U := U) (x := p.val.val) s p.property
  have j : J.pre V ≤ J.pre U := fun _ h' => i h'
  have e : cut (R := J.object) j s = J.restriction V t := Subtype.ext (funext fun q => (ht q).symm)
  refine (germ_cut (R := J.object) (x := p.val) j hx s).symm.trans ?_
  refine (congrArg (germAt J.object (U := J.pre V) (x := p.val) hx) e).trans ?_
  refine Eq.trans ?_ (congrArg (J.stalkQuotient p.val) (ht ⟨p.val,hx⟩))
  exact (J.germRestrict_apply _ hx t).symm

theorem germ_pull (s : I.ring (I.pre U)) (p : J.pre U) :
    germAt J.object (U := J.pre U) (x := p.val) p.property (pull hle U s) =
      pullStalk hle p.val
        (germAt I.object (U := I.pre U) (x := point hle p.val) p.property s) := by
  refine (germ_section J (pull hle U s) p).trans ?_
  refine Eq.trans ?_ (congrArg (pullStalk hle p.val)
    (germ_section I s ⟨point hle p.val,p.property⟩)).symm
  exact (pullStalk_quotient hle p.val (s.val ⟨point hle p.val,p.property⟩)).symm


end WeilOrder
end DivisorNeighborhoods.Lecture
