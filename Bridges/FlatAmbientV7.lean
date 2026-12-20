module

public import Bridges.LineClass

/-!
# The flat extension on its open neighborhood in v7

A locally constant unitary cocycle gives a holomorphic transition unit
on every subopen of every overlap. The line sheaf descended by ANNS II.3
has exactly these transitions.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Line.Unitary
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] [T2Space X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} (h : A.Pure n) {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x : X, ∃ i, x ∈ V i) (b : Ueda.Flat.Cocycle V)

def ambientCoefficient (i j : I) {T : Opens X}
    (hi : T ≤ ⟨V i,ho i⟩) (hj : T ≤ ⟨V j,ho j⟩) : A.Ring T :=
  letI := h.charted
  Neighborhood.ambient h (U := T) (b.toComplex V i j)
    ((flatLine h ho b).hol i j |>.mono (fun _ hx => ⟨hi hx,hj hx⟩))

theorem ambientInverse (i j : I) {T : Opens X}
    (hi : T ≤ ⟨V i,ho i⟩) (hj : T ≤ ⟨V j,ho j⟩) :
    ambientCoefficient h ho b i j hi hj * ambientCoefficient h ho b j i hj hi = 1 := by
  apply Subtype.ext
  funext x
  exact (b.toComplex_law V i j i x.val ⟨⟨hi x.property,hj x.property⟩,hi x.property⟩).trans
    ((ofLine h (flatLine h ho b)).id i x.val (hi x.property))

/-- Descent on the entire ambient open cover before restriction to Y. -/
def ambientSystem : System A.object.space.toRingedSpace where
  I := I
  U i := ⟨V i,ho i⟩
  cover := top_unique fun x _ => Opens.mem_iSup.mpr (hc x)
  unit i j _ hi hj :=
    ⟨ambientCoefficient h ho b i j hi hj,ambientCoefficient h ho b j i hj hi,
      ambientInverse h ho b i j hi hj,ambientInverse h ho b j i hj hi⟩
  res _ _ _ _ _ _ _ := rfl
  law i j k _ hi hj hk := by
    apply Units.ext
    apply Subtype.ext
    funext x
    exact b.toComplex_law V i j k x.val ⟨⟨hi x.property,hj x.property⟩,hk x.property⟩

theorem ambientValue (i j : I) {T : Opens X}
    (hi : T ≤ (ambientSystem h ho hc b).U i) (hj : T ≤ (ambientSystem h ho hc b).U j)
    (p : T) :
    A.object.value (U := T) p ((ambientSystem h ho hc b).atlas.g i j hi hj) =
      b.toComplex V i j p.val := by
  rw [(ambientSystem h ho hc b).transition i j hi hj]
  exact Atlas.value (A := A) (W := T) (ambientCoefficient h ho b i j hi hj) p

end DivisorNeighborhoods.Lecture.Line.Unitary
