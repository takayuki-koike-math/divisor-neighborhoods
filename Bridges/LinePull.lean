module

public import Bridges.LineRestriction

/-!
# Restriction of a global section of an invertible module

The map on each coefficient is pullback along the inclusion of closed
spaces. This gives restriction of sections over the whole support, and
preserves generating sections.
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
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} {ι : Type} {W : ι → Set X}

namespace Frames
open WeilOrder
variable {F : Frames A ι} {I J K : DefiningIdeal A.object}

def Covers (F : Frames A ι) (J : DefiningIdeal A.object) :=
  ∀ x ∈ J.support, ∃ i, x ∈ F.U i

abbrev Global (F : Frames A ι) (J : DefiningIdeal A.object) (hJ : F.Covers J) :=
  H0 (F.system J hJ).sheaf

variable {hI : F.Covers I} {hJ : F.Covers J} {hK : F.Covers K}

def component (s : F.Global I hI) (i : ι) : I.ring (I.pre (F.U i)) :=
  (F.system I hI).coord s i

theorem component_law (s : F.Global I hI) (i j : ι) (p : I.base)
    (hi : p.val ∈ F.U i) (hj : p.val ∈ F.U j) :
    (component s i).val ⟨p,hi⟩ = F.transition I i j p hi hj * (component s j).val ⟨p,hj⟩ :=
  (compatible_iff (F := F) hI _).mp ((F.system I hI).compatible s) i j p hi hj

theorem component_ext {s t : F.Global I hI} (h : ∀ i, component s i = component t i) :
    s = t := (F.system I hI).coord_ext h

theorem generates_iff (s : F.Global I hI) :
    Generates s ↔ ∀ i, IsUnit (component s i) :=
  (F.system I hI).generates s

variable (a : ∀ V, I.onOpen V ≤ J.onOpen V)

theorem pull_transition (i j : ι) (p : J.base) (hi : p.val ∈ F.U i) (hj : p.val ∈ F.U j) :
    Ideal.Quotient.factor ((inclusion_iff _ _).mp a p.val)
      (F.transition I i j (WeilOrder.point a p) hi hj) = F.transition J i j p hi hj :=
  rfl

theorem pull_compatible (hJ : F.Covers J) (s : F.Global I hI) :
    (F.system J hJ).Compatible (fun i => pull a (F.U i) (component s i)) := by
  apply (compatible_iff (F := F) hJ _).mpr
  intro i j p hi hj
  let e := Ideal.Quotient.factor ((inclusion_iff _ _).mp a p.val)
  have he := congrArg e (component_law s i j (WeilOrder.point a p) hi hj)
  rw [map_mul] at he
  exact he

def pullSection (a : ∀ V, I.onOpen V ≤ J.onOpen V) (hJ : F.Covers J)
    (s : F.Global I hI) : F.Global J hJ :=
  (F.system J hJ).assemble _ (pull_compatible a hJ s)

theorem component_pull (hJ : F.Covers J) (s : F.Global I hI) (i : ι) :
    component (pullSection a hJ s) i = pull a (F.U i) (component s i) :=
  (F.system J hJ).coord_assemble _ (pull_compatible a hJ s) i

theorem pull_generates (hJ : F.Covers J) {s : F.Global I hI} (hs : Generates s) :
    Generates (pullSection a hJ s) := by
  apply (generates_iff _).mpr
  intro i
  rw [component_pull]
  exact ((generates_iff s).mp hs i).map _

theorem pull_comp (b : ∀ V, J.onOpen V ≤ K.onOpen V) (s : F.Global I hI) :
    pullSection b hK (pullSection a hJ s) =
      pullSection (I := I) (J := K) (fun V => (a V).trans (b V)) hK s := by
  apply component_ext
  intro i
  rw [component_pull,component_pull,component_pull]
  exact pull_trans a b _

end Frames
end Line
end DivisorNeighborhoods.Lecture
