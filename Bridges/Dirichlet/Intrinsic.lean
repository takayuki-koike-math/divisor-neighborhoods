module

public import Bridges.TraceTensorSpaceV7

/-! # The intrinsic densities in Lemmas 2.2 and 2.3 -/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor

open ANNS.ChapterIII ComplexTangent Kahler
open scoped Manifold ContDiff InnerProductSpace

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}
    (R : Reader κ) (hn : 2 ≤ n) (a : forms n Ω) (x : X)

include hn in
theorem Reader.contract_extend :
    contract (R.extend a x) = extendScalar Ω (curvatureTrace κ.toBackground a.val) x := by
  by_cases h : x ∈ Ω
  · rw [Reader.extend, extendScalar, dite_eq_left h, dite_eq_left h]
    exact readAt_contract κ (by omega) (R.inside _) a
  · simp [Reader.extend, extendScalar, h]

include hn in
theorem Reader.norm_sq_extend :
    ‖R.extend a x‖ ^ 2 = extendScalar Ω (tensorPair κ.toBackground a.val a.val) x := by
  by_cases h : x ∈ Ω
  · rw [← real_inner_self_eq_norm_sq, Reader.extend, extendScalar, dite_eq_left h, dite_eq_left h]
    exact readAt_inner κ hn (R.inside _) a a
  · simp [Reader.extend, extendScalar, h]

include hn in
/-- The top coefficient of the square relative to Kähler volume.
The reality of the form is part of its tensor representation. -/
theorem Reader.square_extend :
    contract (R.extend a x) ^ 2 - ‖R.extend a x‖ ^ 2 =
      extendScalar Ω (traceIntegrand κ.toBackground (LinearEquiv.refl ℂ (H n)) a.val a.val) x := by
  rw [R.contract_extend hn, R.norm_sq_extend hn, sq]
  by_cases h : x ∈ Ω
  · simp only [extendScalar, dite_eq_left h]
    exact (trace_difference κ.toBackground _ a.val a.val a.property.1 _).symm
  · simp [extendScalar, h]

end DivisorNeighborhoods.Trace.Tensor
