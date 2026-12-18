module

public import Bridges.LineLift

/-!
# Restriction of a generating section in Lemma 4.1

Use the actual sheaves of sections on Y_k and (j+1)D.
The comparison maps factor the restriction of a global section
to Y_j, preserving the given generator on the reduced space.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace Line
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X}
    {n : ℕ} {ι : Type} {D : Weil.Divisor A.object}



open WeilOrder

theorem supportAnalytic (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) :
    AnalyticSubset A.object (supportOf A D) :=
  Weil.analytic_support (example_2_31_i A.manifold) D

/-- The defining ideal of (j+1)D. -/
abbrev thick (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) (j : ℕ) :=
  power (divisorIdeal A.manifold D) (j+1)

variable (hd : Weil.Effective D) {j k : ℕ}

include hd in
theorem intoThick (a : j ≤ k) :
    ∀ V, (thick A D k).onOpen V ≤ (Neighborhood.ideal A (supportOf A D) j).onOpen V :=
  (powers_iff _ _ _ _).mpr fun x =>
    (right_stalk A.manifold hd x (k+1)).trans (Ideal.pow_le_pow_right (Nat.succ_le_succ a))

include hd in
theorem outOfThick (hc : IsCompact (supportOf A D)) (a : mMax D hc * (j+1) ≤ k+1) :
    ∀ V, (Neighborhood.ideal A (supportOf A D) k).onOpen V ≤ (thick A D j).onOpen V :=
  (powers_iff _ _ _ _).mpr fun x =>
    (Ideal.pow_le_pow_right a).trans (left_stalk A.manifold hd hc x (j+1))

namespace Frames
variable {F : Frames A ι} {hF : supportOf A D ⊆ ⋃ i, (F.U i : Set X)}

theorem covers_thick (F : Frames A ι) (hd : Weil.Effective D)
    (hF : supportOf A D ⊆ ⋃ i, (F.U i : Set X)) (j : ℕ) :
    F.Covers (thick A D j) := by
  intro x hx
  have hu : x ∈ supportOf A D := (divisor_support A.manifold hd (Nat.succ_pos j)).le hx
  exact mem_iUnion.mp (hF hu)

/-- Restrict the same transition data on (j+1)D. -/
abbrev onThick (F : Frames A ι) (hd : Weil.Effective D)
    (hF : supportOf A D ⊆ ⋃ i, (F.U i : Set X)) (j : ℕ) :=
  (F.system _ (F.covers_thick hd hF j)).sheaf

def toPower (a : j ≤ k) (s : H0 (F.onThick hd hF k)) :
    H0 (F.onPower (supportAnalytic A D) hF j) :=
  pullSection (intoThick hd a) (F.covers_power (supportAnalytic A D) hF j) s

def toThick (hc : IsCompact (supportOf A D)) (a : mMax D hc * (j+1) ≤ k+1)
    (s : H0 (F.onPower (supportAnalytic A D) hF k)) : H0 (F.onThick hd hF j) :=
  pullSection (outOfThick hd hc a) (F.covers_thick hd hF j) s

theorem toPower_generates (a : j ≤ k) {s : H0 (F.onThick hd hF k)} (hs : Generates s) :
    Generates (toPower hd a s) :=
  pull_generates (intoThick hd a) _ hs

theorem toThick_generates (hc : IsCompact (supportOf A D)) (a : mMax D hc * (j+1) ≤ k+1)
    {s : H0 (F.onPower (supportAnalytic A D) hF k)} (hs : Generates s) :
    Generates (toThick hd hc a s) :=
  pull_generates (outOfThick hd hc a) _ hs

theorem toPower_toThick (hc : IsCompact (supportOf A D)) (a : mMax D hc * (j+1) ≤ k+1)
    {l : ℕ} (b : l ≤ j) (c : l ≤ k) (s : H0 (F.onPower (supportAnalytic A D) hF k)) :
    toPower hd b (toThick hd hc a s) = down c s :=
  pull_comp (outOfThick hd hc a) (intoThick hd b) s


end Frames
end Line
end DivisorNeighborhoods.Lecture
