module

public import ANNS.ChapterIII.DivisorManifold
public import ANNS.ChapterIII.DivisorPicard
public import ANNS.ChapterII.FramePullbackPicard
public import Bridges.LectureDivisor
public import Bridges.LectureStalk

/-!
# Local equations for the ANNS Cartier twist

The effective Weil equations used to construct the metric also
trivialize the subsheaf of meromorphic functions O(D) in ANNS III.2.65.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

open Fractions
namespace DivisorEquation.Local

variable {R : LocRingSpC} {h : IsComplexManifold R} {D : Weil.Divisor R}
    {U V W : Opens R.space} (f : Local h D U) (g : Local h D V)

theorem defines : Cartier.Defines (Cartier.ofWeil h D) (liftUnit f.regular) :=
  (Principal.equation_iff h D _).mp f.divisor

def chart : Cartier.Twist.Equation (Cartier.ofWeil h D) := ⟨U,_,f.defines⟩

theorem canonical (hd : Cartier.Effective (Cartier.ofWeil h D)) :
    Cartier.Twist.coefficient hd f.defines = f.eqn :=
  incl_injective R U (Cartier.Twist.canonical_coordinate hd f.defines)

theorem canonical_cut (hd : Cartier.Effective (Cartier.ofWeil h D)) (i : W ≤ U) :
    Cartier.Twist.coefficient hd (f.defines.res i) = cut (R := R) i f.eqn := by
  apply incl_injective R W
  rw [Cartier.Twist.coefficient, Cartier.Twist.canonical_coordinate hd (f.defines.res i), lift_cut]
  rfl

/-- The same equation generates the canonical section, and its
reciprocal generates the meromorphic line. -/
theorem expansion (hd : Cartier.Effective (Cartier.ofWeil h D)) :
    Cartier.Twist.cutO _ (show U ≤ ⊤ from le_top) (Cartier.Twist.canonical hd) =
      f.eqn • Cartier.Twist.frame f.defines :=
  Cartier.Twist.canonical_expansion hd f.regular f.defines

/-- The sign is fixed already on the ambient overlap, before reducing
modulo any power of the ideal. -/
theorem change :
    Cartier.Twist.Eqn.change f.defines g.defines inf_le_left inf_le_right = f.ratio g := by
  apply (f.ratio_exists g).unique
  · exact Cartier.Twist.Eqn.ratio f.defines g.defines _ _
  · exact (f.ratio_exists g).exists.choose_spec

end DivisorEquation.Local

namespace WeilFrames

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D)

abbrev twist (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) :=
  Cartier.ofWeil A.manifold D

include F in
theorem effective_twist : Cartier.Effective (twist A D) :=
  (Cartier.Twist.proposition_2_65 A.manifold D).2.2.1.mpr F.effective

theorem zero_divisor :
    Principal.zeroDivisor A.manifold
      (Cartier.ne_of_regular (Cartier.Twist.zero_regular F.effective_twist)) = D :=
  (Cartier.Twist.zero_weil A.manifold F.effective_twist).trans (Cartier.toWeil_ofWeil _ _)

theorem cover_eq : iSup F.base = ⊤ :=
  top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,F.mem x⟩

/-- The ANNS section of the geometric line on the given atlas, read
in the frames used by the growth proof. -/
theorem canonical_value (i : X) {W : Opens X} (j : W ≤ F.base i) (x : W) :
    let J := twist A D
    let b := Cartier.Twist.bundle A J
    let e := (F.localEq i).chart
    let σ := Descent.Frame.resM (show W ≤ ⊤ from le_top)
      (Cartier.Twist.bundleSection J F.effective_twist)
    b.data.read e x.val (b.data.predicate.ev σ x) 0 =
      F.frames.w i x.val := by
  intro J b e σ
  refine (Cartier.Twist.divide_value J e j σ x).trans ?_
  unfold σ
  rw [Cartier.Twist.divide_res, Cartier.Twist.bundleSection, LinearEquiv.apply_symm_apply]
  change A.object.value x (Cartier.Twist.coefficient F.effective_twist
    ((F.localEq i).defines.res j)) = _
  rw [(F.localEq i).canonical_cut F.effective_twist j,
    Atlas.value (A := A) (W := W) (cut (R := A.object) j (F.localEq i).eqn),
    LocalToJet.cut_apply]
  exact (Atlas.extend_eq (F.localEq i).eqn ⟨x.val,j x.property⟩).symm

end WeilFrames
end DivisorNeighborhoods.Lecture
