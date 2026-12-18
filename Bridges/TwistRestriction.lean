module

public import Bridges.TwistPullback

/-!
# Restriction of the intrinsic class to every infinitesimal neighborhood

Specialize the comparison to the powers of the reduced ideal. In
particular the divisor bundle on the left of the Picard obstruction is
independent of all choices of a cover and of local equations.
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

open Descent Descent.Frame RankDescent
open OrderedCech OrderedCech.Comparison
set_option backward.defeqAttrib.useBackward true


namespace Line
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {ι : Type} {D : Weil.Divisor A.object}

/-- The inclusion of the analytic space cut out by I_Y^(k+1). -/
abbrev closedIn (A : ComplexGeometry.Atlas X) (Y : Set X) (k : ℕ) :=
  WeilFrames.inclusion (Neighborhood.ideal A Y k)

/-- Pull back the invertible sheaf from III.2.65. -/
abbrev cartierOn (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) (k : ℕ) :=
  WeilFrames.inverseTwist (Neighborhood.ideal A (supportOf A D) k) D

/-- Class of the restriction, computed by the natural map of Picard groups. -/
abbrev classOn (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) (k : ℕ) :=
  FramePullback.picMap (closedIn A (supportOf A D) k)
    (Cartier.Twist.pic (Cartier.ofWeil A.manifold D))

variable (h : A.Pure n) (hd : Weil.Effective D)
    {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    (hv : supportOf A D ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V)

theorem cartier_iso (k : ℕ) :
    Nonempty (cartierOn A D k ≅ onDivisor h hd k) :=
  (WeilFrames.choose A hd).restricted_iso h (Neighborhood.ideal A (supportOf A D) k)

theorem classOn_eq (k : ℕ) :
    classOn A D k = lineClass (onDivisor h hd k) (divisor_invertible h hd k) :=
  (WeilFrames.choose A hd).restricted_class h (Neighborhood.ideal A (supportOf A D) k)

theorem cartier_formula (k : ℕ) :
    let N := onFlat h (supportAnalytic A D) hV hv b k
    let P := comparisonModule h hd hV hv b k
    ∃ hi : Modules.Invertible N,
      Nonempty (P ≅ (Modules.tensor (Descent.inverseLine hi)).obj (cartierOn A D k)) ∧
      (Nonempty (Structure _ ≅ P) ↔ Nonempty (cartierOn A D k ≅ N)) := by
  intro N P
  obtain ⟨e⟩ := cartier_iso h hd k
  obtain ⟨i,⟨u⟩,v⟩ := divisor_formula h hd hV hv b k
  refine ⟨i,⟨u ≪≫ (Modules.tensor (Descent.inverseLine i)).mapIso e.symm⟩,v.trans ?_⟩
  exact ⟨fun ⟨g⟩ => ⟨e ≪≫ g⟩,fun ⟨g⟩ => ⟨e.symm ≪≫ g⟩⟩

theorem cartier_flat_iff (k : ℕ) :
    FlatNear h (supportAnalytic A D) k (cartierOn A D k) ↔
      FlatNear h (supportAnalytic A D) k (onDivisor h hd k) := by
  obtain ⟨e⟩ := cartier_iso h hd k
  constructor
  · rintro ⟨J,U,ho,hc,t,⟨g⟩⟩
    exact ⟨J,U,ho,hc,t,⟨e.symm ≪≫ g⟩⟩
  rintro ⟨J,U,ho,hc,t,⟨g⟩⟩
  exact ⟨J,U,ho,hc,t,⟨e ≪≫ g⟩⟩

omit [SecondCountableTopology X] in
theorem unitary_invertible {Y : Set X} (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, V i) (k : ℕ) : Modules.Invertible (onFlat h hy hV hc b k) :=
  Frames.onPower_invertible _ hy hc k

abbrev unitaryClass {Y : Set X} (hy : AnalyticSubset A.object Y)
    (hc : Y ⊆ ⋃ i, V i) (k : ℕ) :=
  lineClass _ (unitary_invertible h hV b hy hc k)

/-- Classes represented by unitary locally constant transitions on
some neighborhood of the closed set. -/
def unitaryClasses {Y : Set X} (hy : AnalyticSubset A.object Y) (k : ℕ) :
    Set (Pic (Frames.space (Neighborhood.ideal A Y k))) :=
  {p | ∃ (J : Type) (U : J → Set X) (ho : ∀ i, IsOpen (U i)) (hc : Y ⊆ ⋃ i, U i)
    (t : Ueda.Flat.Cocycle U), p = unitaryClass h ho t hy hc k}

theorem classOn_mem_iff (k : ℕ) :
    classOn A D k ∈ unitaryClasses h (supportAnalytic A D) k ↔
      FlatNear h (supportAnalytic A D) k (onDivisor h hd k) := by
  rw [classOn_eq h hd]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => class_eq_iff _ _

theorem difference (k : ℕ) :
    lineClass _ (comparison_invertible h hd hV hv b k) =
      classOn A D k - unitaryClass h hV b (supportAnalytic A D) hv k := by
  obtain ⟨hi,hi',_⟩ := divisor_formula h hd hV hv b k
  have e := (class_eq_iff (comparison_invertible h hd hV hv b k)
    (Framing.invertible_tensor (divisor_invertible h hd k) (inverse_invertible hi))).mpr hi'
  rw [e,Framing.remark_3_104_tensor (divisor_invertible h hd k) (inverse_invertible hi),
    inverse_class,← sub_eq_add_neg,classOn_eq h hd]

theorem classOn_eq_iff_lift (k : ℕ) :
    classOn A D k = unitaryClass h hV b (supportAnalytic A D) hv k ↔
      ∃ z : H0 (comparisonModule h hd hV hv b 0), Generates z ∧ extendsTo h hd hV hv b z k := by
  rw [classOn_eq h hd]
  exact (class_eq_iff _ _).trans (flat_iff_center h hd hV hv b k)

end Line
end DivisorNeighborhoods.Lecture
