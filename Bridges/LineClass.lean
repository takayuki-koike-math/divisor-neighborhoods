module

public import Bridges.LineComparison
public import Bridges.LineDivisor

/-!
# The divisor line and the comparison module on Y_k

The divisor line uses the cocycle of actual equations for D. The
unitary flat bundle can be given on any cover of an ambient neighborhood.
We retain the entire closed-space module, including nilpotents.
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

variable (h : A.Pure n) (hd : Weil.Effective D) {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    (hv : supportOf A D ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V)

theorem covers_support (F : WeilFrames A D) : supportOf A D ⊆ ⋃ i, F.frames.W i :=
  fun x _ => mem_iUnion.mpr (F.cover x)

abbrev onDivisor (k : ℕ) :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  onY h (supportAnalytic A D) (F.frames.bundle h) (covers_support F) k

theorem divisor_invertible (k : ℕ) : Modules.Invertible (onDivisor h hd k) :=
  Frames.onPower_invertible _ (supportAnalytic A D) (covers_support (WeilFrames.choose A hd)) k

abbrev divisorCommon :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  common hV hv (F.frames.bundle h).isOpen (covers_support F) b

abbrev comparisonModule (k : ℕ) :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  let L := F.frames.bundle h
  let p := divisorCommon h hd hV hv b
  let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
  onY h (supportAnalytic A D) C p.covers k

theorem comparison_invertible (k : ℕ) :
    Modules.Invertible (comparisonModule h hd hV hv b k) :=
  Frames.onPower_invertible _ (supportAnalytic A D)
    (divisorCommon h hd hV hv b).covers k

theorem divisor_formula (k : ℕ) :
    let N := onFlat h (supportAnalytic A D) hV hv b k
    let P := comparisonModule h hd hV hv b k
    ∃ hi : Modules.Invertible N,
      Nonempty (P ≅ (Modules.tensor (Descent.inverseLine hi)).obj (onDivisor h hd k)) ∧
      (Nonempty (Structure _ ≅ P) ↔ Nonempty (onDivisor h hd k ≅ N)) :=
  comparison_formula h (supportAnalytic A D) (covers_support (WeilFrames.choose A hd)) k
    ((WeilFrames.choose A hd).frames.bundle h) hV hv b

theorem isomorphic_iff (k : ℕ) :
    Nonempty (onDivisor h hd k ≅ onFlat h (supportAnalytic A D) hV hv b k) ↔
      ∃ z : H0 (comparisonModule h hd hV hv b k), Generates z := by
  obtain ⟨_,_,he⟩ := divisor_formula h hd hV hv b k
  exact he.symm.trans trivial_iff


end Line
end DivisorNeighborhoods.Lecture
