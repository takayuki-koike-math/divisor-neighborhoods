module

public import Bridges.EdgeInverse

/-!
# Frames of the ANNS Cartier line

Test the transition on the frame vector obtained from the meromorphic
generator. This avoids dividing by the value of the canonical section
on the support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Ueda Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

open ANNS.ChapterII.Ringed LocalEquation
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D)

abbrev line (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) :=
  Cartier.Twist.bundle A (twist A D)

open Cartier.Twist

/-- On an overlap, the j-th frame vector has readings 1 and gᵢⱼ. -/
theorem vector_transition (i j : X) {x : X} (hx : x ∈ F.frames.W i ∩ F.frames.W j) :
    ∃ u : (line A D).V x,
      (line A D).data.read (F.localEq j).chart x u 0 = 1 ∧
      (line A D).data.read (F.localEq i).chart x u 0 = F.frames.g i j x := by
  let W := F.base i ⊓ F.base j
  let p : W := ⟨x,hx⟩
  let f := F.localEq i
  let g := F.localEq j
  let r : W ≤ F.base i := inf_le_left
  let t : W ≤ F.base j := inf_le_right
  let v := Cartier.Twist.frame (g.defines.res t)
  refine ⟨(line A D).data.predicate.ev ((divide (twist A D) W).symm v) p,?_,?_⟩
  · refine (recover_value (twist A D) g.chart t v p).trans ?_
    change A.object.value p (coord (g.defines.res t) (Cartier.Twist.frame (g.defines.res t))) = _
    rw [coord_frame,map_one]
  · refine (recover_value (twist A D) f.chart r v p).trans ?_
    have hc : (f.ratio g).val = coord (f.defines.res r) v := by
      rw [← f.change g]
      exact Eqn.coeff f.defines g.defines r t
    change A.object.value p (coord (f.defines.res r) v) = Atlas.extend (f.ratio g).val x
    rw [← hc,Atlas.value (A := A) (W := W) (f.ratio g).val]
    exact (Atlas.extend_eq (f.ratio g).val p).symm

/-- Scalar coordinates for all vectors of the actual Cartier line. -/
theorem read_transition (i j : X) (x : X) (hx : x ∈ F.frames.W i ∩ F.frames.W j)
    (u : (line A D).V x) :
    (line A D).data.read (F.localEq i).chart x u 0 =
      F.frames.g i j x * (line A D).data.read (F.localEq j).chart x u 0 := by
  obtain ⟨v,hv,hv'⟩ := F.vector_transition i j hx
  let P := (line A D).data
  let e := (F.localEq j).chart
  have hj : x ∈ P.U e := hx.2
  let c := P.read e x u 0
  have he : u = c • v := by
    apply (P.frameEquiv e x hj).injective
    change P.read e x u = P.read e x (c • v)
    rw [map_smul]
    funext k
    fin_cases k
    rw [Pi.smul_apply,smul_eq_mul]
    change c = c * (line A D).data.read (F.localEq j).chart x v 0
    rw [hv,mul_one]
  have h := congrArg (fun w => P.read (F.localEq i).chart x w 0) he
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact h.trans ((congrArg (c * ·) hv').trans (mul_comm _ _))

def lineCharts (h : A.Pure n) : LineCharts h (line A D).data (F.frames.bundle h) where
  cover := F.cover
  idx i := (F.localEq i).chart
  inside _ _ hx := hx
  transition := F.read_transition

/-- The reference radius is the pointwise norm of the global ANNS
canonical section of the Cartier bundle. -/
theorem norm_section (h : A.Pure n) :
    letI := h.charted
    letI := h.complex ∞
    let P := (line A D).data
    let G := F.frames.equations h
    ∀ R : Reference (F.frames.bundle h), ∀ i (x : F.base i),
      let σ := Descent.Frame.resM (show F.base i ≤ ⊤ from le_top)
        (bundleSection (twist A D) F.effective_twist)
      let u := P.predicate.ev σ x
      ((F.lineCharts h).metric R).form x.val u u = ((R.radius F.cover G x.val ^ 2 : ℝ) : ℂ) := by
  let := h.charted
  let := h.complex ∞
  intro P G R i x σ u
  have hi : x.val ∈ F.frames.W i := x.property
  refine ((F.lineCharts h).pair_diag R hi u).trans ?_
  rw [R.radius_sq F.cover G hi]
  have he : P.read ((F.lineCharts h).idx i) x.val u 0 = G.w i x.val :=
    F.canonical_value i le_rfl x
  change ((‖P.read ((F.lineCharts h).idx i) x.val u 0‖ ^ 2 * R.r i x.val : ℝ) : ℂ) = _
  rw [he,mul_comm]

end WeilFrames
end DivisorNeighborhoods.Lecture
