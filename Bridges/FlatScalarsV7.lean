module

public import Bridges.LineClass
public import ANNS.ChapterIII.UnitaryFlatValues
public import ANNS.ChapterII.RankDescentLine

/-!
# The transitions of the fixed unitary flat line on the reduced support

Take the rank-one frames from ANNS III.2.123. Read the change of frames
in the structure sheaf using ANNS II.3.103, then evaluate at points.
The resulting circle-valued cocycle uses the original cover.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Line.Unitary
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed RankDescent Descent
open OrderedCech.Comparison
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R : LocRingSpC} {M : Modules.Mod R.space.toRingedSpace}
    (u : SpaceBundle.Flat.Structure R M 1)

/-- The line coefficient is the single entry of the matrix change of
frames on every common subopen. -/
theorem line_entry (i j : u.frames.I) {T : Opens R.space}
    (hi : T ≤ u.frames.U i) (hj : T ≤ u.frames.U j) :
    u.frames.line.atlas.g i j hi hj = (u.frames.transition.g i j hi hj).val 0 0 := by
  refine (congrArg (fun z => (unitSection R.space.toRingedSpace T z).toMul.val)
    (u.frames.line.edge_a i j hi hj)).trans ?_
  rw [u.frames.transition_g i j hi hj]
  exact (u.frames.e i).line_change (u.frames.e j) hi hj

def scalar (i j : u.frames.I) (x : R.space) : ℂ :=
  if h : x ∈ u.frames.U i ⊓ u.frames.U j then
    SpaceBundle.Flat.value (X := R) (u.frames.transition.matrix i j) ⟨x,h⟩ 0 0
  else 1

theorem scalar_eq (i j : u.frames.I) {T : Opens R.space}
    (hi : T ≤ u.frames.U i) (hj : T ≤ u.frames.U j) (x : T) :
    scalar u i j x.val = R.value x (u.frames.line.atlas.g i j hi hj) := by
  rw [scalar,dite_eq_left (show x.val ∈ u.frames.U i ⊓ u.frames.U j from
    ⟨hi x.property,hj x.property⟩),line_entry]
  exact congrArg (fun m : SpaceBundle.LinearGroup 1 => m.val 0 0)
    (SpaceBundle.eval_res (X := R) (le_inf hi hj) x (u.frames.transition.matrix i j)).symm

theorem norm_entry {m : Matrix (Fin 1) (Fin 1) ℂ}
    (hm : m ∈ Matrix.unitaryGroup (Fin 1) ℂ) : ‖m 0 0‖ = 1 := by
  have e := congrArg (fun a : Matrix (Fin 1) (Fin 1) ℂ => a 0 0)
    (Matrix.mem_unitaryGroup_iff.mp hm)
  rw [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fintype.sum_unique,
    Matrix.one_apply_eq] at e
  change m 0 0 * conj (m 0 0) = 1 at e
  have h := congrArg norm e
  rw [norm_mul,Complex.norm_conj,norm_one] at h
  nlinarith [norm_nonneg (m 0 0)]

/-- The unitary cocycle of the chosen flat structure in the convention
that transitions send coordinates in frame j to those in frame i. -/
def phase : Ueda.Flat.Cocycle (fun i => (u.frames.U i).carrier) := by
  refine Ueda.Flat.Cocycle.ofComplex _ (scalar u) ?_ ?_ ?_
  · intro i j x hi hj
    have hx : x ∈ u.frames.U i ⊓ u.frames.U j := ⟨hi,hj⟩
    rw [scalar,dite_eq_left hx]
    exact norm_entry (SpaceBundle.Flat.value_unitary (u.compatible i j) ⟨x,hx⟩)
  · intro i j
    have h := (SpaceBundle.Flat.locally_constant (u.compatible i j)).comp
      (fun a => a 0 0)
    have he : (fun x : ↥((u.frames.U i).carrier ∩ (u.frames.U j).carrier) =>
        scalar u i j x.val) =
        (fun a => a 0 0) ∘ SpaceBundle.Flat.value (X := R) (u.frames.transition.matrix i j) := by
      funext x
      rw [scalar,dite_eq_left (show x.val ∈ u.frames.U i ⊓ u.frames.U j from x.property)]
      rfl
    rw [he]
    exact h
  · intro i j k x hi hj hk
    let T := u.frames.U i ⊓ u.frames.U j ⊓ u.frames.U k
    let z : T := ⟨x,⟨hi,hj⟩,hk⟩
    have a : T ≤ u.frames.U i := inf_le_left.trans inf_le_left
    have b : T ≤ u.frames.U j := inf_le_left.trans inf_le_right
    have c : T ≤ u.frames.U k := inf_le_right
    rw [scalar_eq u i j a b z,scalar_eq u j k b c z,scalar_eq u i k a c z,
      ← map_mul,u.frames.line.atlas.g_mul]

theorem phase_apply (i j : u.frames.I) {T : Opens R.space}
    (hi : T ≤ u.frames.U i) (hj : T ≤ u.frames.U j) (x : T) :
    (phase u).toComplex _ i j x.val = R.value x (u.frames.line.atlas.g i j hi hj) := by
  rw [(phase u).toComplex_on _ _ _ _ (hi x.property) (hj x.property)]
  exact scalar_eq u i j hi hj x

/-- Restricting a transition section to a smaller open gives the same
phase at each of its points. -/
theorem phase_restrict (i j : u.frames.I) {T V : Opens R.space}
    (hi : T ≤ u.frames.U i) (hj : T ≤ u.frames.U j) (h : V ≤ T) (x : V) :
    (phase u).toComplex _ i j x.val =
      R.value x (R.space.presheaf.map (homOfLE h).op (u.frames.line.atlas.g i j hi hj)) := by
  rw [value_res (R := R)]
  exact phase_apply u i j hi hj ⟨x.val,h x.property⟩

end DivisorNeighborhoods.Lecture.Line.Unitary
