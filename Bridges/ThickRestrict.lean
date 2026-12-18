module

public import Bridges.ThickClass

/-!
# Restricting generators through both ideal inclusions in (4.6)

All restrictions use sections of the actual nonreduced structure sheaves.
The thick index j denotes (j+1)D, so the first failure may occur at zero.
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


open WeilOrder
variable (h : A.Pure n) (hd : Weil.Effective D) {j k : ℕ}

theorem thick_le (a : j ≤ k) :
    ∀ V, (thick A D k).onOpen V ≤ (thick A D j).onOpen V :=
  (powers_iff _ _ _ _).mpr fun _ => Ideal.pow_le_pow_right (Nat.succ_le_succ a)

namespace Frames

variable {F : Frames A ι} {hc : supportOf A D ⊆ ⋃ i, (F.U i : Set X)}
    {z : H0 (F.onPower (supportAnalytic A D) hc 0)}

def thickDown (a : j ≤ k) (s : H0 (F.onThick hd hc k)) :
    H0 (F.onThick hd hc j) :=
  pullSection (thick_le (D := D) a) (F.covers_thick hd hc j) s

theorem thickDown_generates (a : j ≤ k) {s : H0 (F.onThick hd hc k)} (hs : Generates s) :
    Generates (thickDown hd a s) :=
  pull_generates (thick_le (D := D) a) _ hs

theorem thickDown_zero (a : j ≤ k) (s : H0 (F.onThick hd hc k)) :
    toPower hd (Nat.zero_le _) (thickDown hd a s) = toPower hd (Nat.zero_le _) s :=
  pull_comp (thick_le (D := D) a) (intoThick hd (Nat.zero_le j)) s

theorem liftsOnThick_mono (a : j ≤ k) (he : liftsOnThick hd z k) : liftsOnThick hd z j := by
  obtain ⟨s,hs,ht⟩ := he
  exact ⟨thickDown hd a s,thickDown_generates hd a hs,(thickDown_zero hd a s).trans ht⟩

end Frames

theorem thick_mono (a : j ≤ k)
    (he : classThick A D k ∈ unitaryThickClasses h hd k) :
    classThick A D j ∈ unitaryThickClasses h hd j := by
  obtain ⟨I,V,ho,hc,b,s,hs⟩ := (classThick_mem_iff h hd k).mp he
  exact (classThick_mem_iff h hd j).mpr
    ⟨I,V,ho,hc,b,
      Frames.thickDown hd (hc := (divisorCommon h hd ho hc b).covers) a s,
      Frames.thickDown_generates hd (hc := (divisorCommon h hd ho hc b).covers) a hs⟩

theorem to_thick (hY : IsCompact (supportOf A D)) (a : mMax D hY * (j+1) ≤ k+1)
    (he : classOn A D k ∈ unitaryClasses h (supportAnalytic A D) k) :
    classThick A D j ∈ unitaryThickClasses h hd j := by
  obtain ⟨I,V,ho,hc,b,s,hs⟩ := (flatNear_iff h hd k).mp ((classOn_mem_iff h hd k).mp he)
  exact (classThick_mem_iff h hd j).mpr
    ⟨I,V,ho,hc,b,
      Frames.toThick hd (hF := (divisorCommon h hd ho hc b).covers) hY a s,
      Frames.toThick_generates hd (hF := (divisorCommon h hd ho hc b).covers) hY a hs⟩

theorem from_thick (a : j ≤ k)
    (he : classThick A D k ∈ unitaryThickClasses h hd k) :
    classOn A D j ∈ unitaryClasses h (supportAnalytic A D) j := by
  obtain ⟨I,V,ho,hc,b,s,hs⟩ := (classThick_mem_iff h hd k).mp he
  exact (classOn_mem_iff h hd j).mpr ((flatNear_iff h hd j).mpr
    ⟨I,V,ho,hc,b,
      Frames.toPower hd (hF := (divisorCommon h hd ho hc b).covers) a s,
      Frames.toPower_generates hd (hF := (divisorCommon h hd ho hc b).covers) a hs⟩)

end Line
end DivisorNeighborhoods.Lecture
