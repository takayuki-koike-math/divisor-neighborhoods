module

public import ANNS.ChapterIII.WeilLocalEquations
public import Bridges.LectureSections

/-!
# Holomorphic equations of an effective divisor in ANNS III.2

The divisor classes in III.2.67 are multiplicative. Their identity
corresponds to the zero Weil divisor. We use the unique invertible
holomorphic quotient on each overlap.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open LocalEquation Fractions
open QuotientCoherence (germAt)
open TopologicalSpace Set Filter
open scoped Topology Manifold ContDiff nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace DivisorEquation

variable {R : LocRingSpC} {h : IsComplexManifold R} {D : Weil.Divisor R}
    {U V : Opens R.space}

/-- A holomorphic local defining section with the right Weil divisor,
including the multiplicities. -/
structure Local (h : IsComplexManifold R) (D : Weil.Divisor R) (U : Opens R.space) where
  eqn : Sections R.space U
  regular : Regular R eqn
  divisor : Principal.divisorOn h (liftUnit regular) = Principal.restrictTo h U D

theorem local_exists (h : IsComplexManifold R) (hd : Weil.Effective D) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ Nonempty (Local h D U) := by
  obtain ⟨U,hx,a,ha,he⟩ := Principal.local_holomorphic h hd x
  exact ⟨U,hx,⟨⟨a,ha,he⟩⟩⟩

theorem support_eq (h : IsComplexManifold R) (hd : Weil.Effective D) :
    Weil.support D = Along.zeros (Principal.positiveEquations h D) :=
  (congrArg Weil.support (Principal.recover_effective h hd)).symm.trans
    (Principal.support h (Principal.product_ne h D))

theorem empty_interior (h : IsComplexManifold R) (hd : Weil.Effective D) :
    interior (Weil.support D) = ∅ := by
  rw [support_eq h hd]
  exact eq_empty_of_forall_notMem fun x hx =>
    Principal.product_ne h D x ((Along.interior_zeros h).mp hx)

namespace Local
variable (f : Local h D U) (g : Local h D V)

theorem associated (hd : Weil.Effective D) (p : U) :
    Associated ((Principal.positiveEquations h D).germ p.val) (germAt R p.property f.eqn) := by
  have he := (Principal.equation_iff h D _).mp f.divisor
  rw [Cartier.ofWeil_effective h hd] at he
  have ec := Cartier.defines_iff.mp he p
  change Cartier.cl _ (atUnit R p (liftUnit f.regular)) = _ at ec
  rw [at_lift] at ec
  exact ((Cartier.same_positive (f.regular p)
    (Cartier.regular_of_ne h (Principal.product_ne h D) p.val)).mp ec).symm

theorem support_iff (hd : Weil.Effective D) (p : U) :
    p.val ∈ Weil.support D ↔ R.value p f.eqn = 0 := by
  rw [support_eq h hd]
  exact Along.value_zero_iff (f.associated hd) p

/-- The overlap unit in III.2.64 is uniquely determined even across the
zero set. No division of the scalar values at zeros is used. -/
theorem ratio_exists :
    ∃! a : (Sections R.space (U ⊓ V))ˣ, holUnits R _ a =
      resUnit inf_le_left (liftUnit f.regular) / resUnit inf_le_right (liftUnit g.regular) :=
  Principal.overlap_unit h D f.divisor g.divisor inf_le_left inf_le_right

def ratio : (Sections R.space (U ⊓ V))ˣ := (f.ratio_exists g).exists.choose

theorem relation :
    cut (R := R) (inf_le_left (a := U) (b := V)) f.eqn =
      (f.ratio g).val * cut (R := R) (inf_le_right (a := U) (b := V)) g.eqn := by
  have he : holUnits R (U ⊓ V) (f.ratio g) =
      resUnit inf_le_left (liftUnit f.regular) / resUnit inf_le_right (liftUnit g.regular) :=
    (f.ratio_exists g).exists.choose_spec
  rw [lift_cut,lift_cut] at he
  have hh : holUnits R (U ⊓ V) (f.ratio g) * liftUnit (g.regular.cut_section inf_le_right) =
      liftUnit (f.regular.cut_section inf_le_left) := by rw [he,div_mul_cancel]
  have eq := congrArg Units.val hh.symm
  apply incl_injective R _
  rw [map_mul]
  exact eq

theorem value_relation (p : ↥(U ⊓ V)) :
    R.value (U := U) ⟨p.val,p.property.1⟩ f.eqn =
      R.value p (f.ratio g).val * R.value (U := V) ⟨p.val,p.property.2⟩ g.eqn := by
  have left := congrArg (R.germValue p.val) (LocalEquation.germ_cut
    (R := R) (inf_le_left (a := U) (b := V)) p.property f.eqn)
  have right := congrArg (R.germValue p.val) (LocalEquation.germ_cut
    (R := R) (inf_le_right (a := U) (b := V)) p.property g.eqn)
  refine left.symm.trans ?_
  change R.value p (cut (R := R) (inf_le_left (a := U) (b := V)) f.eqn) = _
  rw [f.relation g,map_mul]
  exact congrArg (R.value p (f.ratio g).val * ·) right

end Local
end DivisorEquation

open DivisorEquation

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {D : Weil.Divisor A.object}

/-- A choice of genuine equations, one around each point. -/
structure WeilFrames (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) where
  effective : Weil.Effective D
  base : X → Opens X
  mem : ∀ x, x ∈ base x
  localEq : ∀ x, DivisorEquation.Local A.manifold D (base x)

namespace WeilFrames

def choose (A : ComplexGeometry.Atlas X) {D : Weil.Divisor A.object} (hd : Weil.Effective D) :
    WeilFrames A D where
  effective := hd
  base x := (local_exists A.manifold hd x).choose
  mem x := (local_exists A.manifold hd x).choose_spec.1
  localEq x := Classical.choice (local_exists A.manifold hd x).choose_spec.2

variable (F : WeilFrames A D)

def frames : HolomorphicFrames A (Weil.support D) X where
  base := F.base
  cover x := ⟨x,F.mem x⟩
  localEq x := (F.localEq x).eqn
  ratio i j := (F.localEq i).ratio (F.localEq j)
  support i p := by
    have he := (F.localEq i).support_iff F.effective p
    exact he.trans (by rw [Atlas.value (A := A) (W := F.base i) (F.localEq i).eqn])
  empty_interior := DivisorEquation.empty_interior A.manifold F.effective
  relation i j p := by
    have he := (F.localEq i).value_relation (F.localEq j) p
    rw [Atlas.value (A := A) (W := F.base i) (F.localEq i).eqn,
      Atlas.value (A := A) (W := F.base i ⊓ F.base j)
        ((F.localEq i).ratio (F.localEq j)).val,
      Atlas.value (A := A) (W := F.base j) (F.localEq j).eqn] at he
    exact he

theorem cover (x : X) : ∃ i, x ∈ F.frames.W i := ⟨x,F.mem x⟩

end WeilFrames
end DivisorNeighborhoods.Lecture
