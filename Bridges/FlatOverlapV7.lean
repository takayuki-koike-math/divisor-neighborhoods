module

public import ANNS.ChapterIII.UnitaryFlatValues

/-!
# Unitary transitions on the neighbourhood

The rank-one case of the reduced-space criterion of ANNS III.2.123.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture.Line.Unitary
open TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

/-- On a reduced complex space the locally constant circle-valued
coefficient yields a locally unitary constant matrix in the structure sheaf. -/
theorem flatOverlap {R : LocRingSpC} (hr : IsComplexSpace R) (hd : Reduced R)
    {D : Opens R.space} (g : SpaceBundle.Mat R 1 D)
    (hc : IsLocallyConstant (fun p : D => R.value p (g.val 0 0)))
    (hu : ∀ p : D, ‖R.value p (g.val 0 0)‖ = 1) : SpaceBundle.Flat.OnOverlap R g := by
  refine SpaceBundle.Flat.of_reduced hr hd ?_ ?_
  · have e : SpaceBundle.Flat.value (X := R) g =
        (fun z : ℂ => Matrix.of (fun _ _ : Fin 1 => z)) ∘
          (fun p : D => R.value p (g.val 0 0)) := by
      funext x
      apply Matrix.ext
      intro i j
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
      rfl
    rw [e]
    exact hc.comp _
  · intro x
    apply Matrix.mem_unitaryGroup_iff.mpr
    apply Matrix.ext
    intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0,Matrix.star_eq_conjTranspose,
      Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply_eq]
    change R.value x (g.val 0 0) * conj (R.value x (g.val 0 0)) = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu x,one_pow,Complex.ofReal_one]

end DivisorNeighborhoods.Lecture.Line.Unitary
