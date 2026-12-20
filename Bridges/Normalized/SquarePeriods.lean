module

public import Bridges.Normalized.MarkedModel

/-!
# The periods and zero section of the square suspension in §3

Identify the paper's quotient by the square lattice with the center
of the marked ANNS suspension using the same additive coordinate.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.MarkedFiber
open Set Projection
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem same_base (z : Circle) (x y : ℂ) :
    (model z).base x = (model z).base y ↔ squareProjection x = squareProjection y := by
  have ker : squareLattice ≤ (model z).base.ker := by
    unfold squareLattice
    rw [AddSubgroup.closure_le]
    rintro a (rfl|ha)
    · exact (model z).one
    · rw [show a = Complex.I from ha]
      exact (model z).tau
  rw [← sub_eq_zero,← map_sub,← sub_eq_zero (a := squareProjection x),← map_sub]
  constructor
  · intro h
    obtain ⟨m,n,e⟩ := (model z).period_iff.mp h
    have h₁ : (1 : ℂ) ∈ squareLattice := AddSubgroup.subset_closure (by simp)
    have hi : Complex.I ∈ squareLattice := AddSubgroup.subset_closure (by simp)
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [e,periods]
    simpa only [zsmul_eq_mul,mul_one] using
      squareLattice.add_mem (squareLattice.zsmul_mem h₁ m) (squareLattice.zsmul_mem hi n)
  · intro h
    exact ker ((QuotientAddGroup.eq_zero_iff _).mp h)

theorem zero_equiv (z : Circle) :
    ∃ g : Square ≃ (model z).center, ∀ x ∈ (model z).strip,
      (g (squareProjection x)).val = (model z).point (x,0) := by
  let S := model z
  let f : Square → S.center := fun p => ⟨S.zeroSection (S.base (liftPoint p)),S.zero_mem _⟩
  have hp (p : Square) : squareProjection (liftPoint p) = p :=
    (QuotientAddGroup.mk'_surjective squareLattice p).choose_spec
  have hf (x : ℂ) : (f (squareProjection x)).val = S.zeroSection (S.base x) :=
    congrArg S.zeroSection ((same_base z _ _).mpr (hp _))
  have hinj : Function.Injective f := by
    intro a b h
    have he := S.down_zero.injective (congrArg Subtype.val h)
    exact (hp a).symm.trans (((same_base z _ _).mp he).trans (hp b))
  have hsurj : Function.Surjective f := by
    rintro ⟨_,p,rfl⟩
    obtain ⟨x,hx⟩ := S.lattice.surjective p
    exact ⟨squareProjection x,Subtype.ext ((hf x).trans (congrArg S.zeroSection hx))⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun x hx => (hf x).trans (S.point_zero hx).symm⟩

end DivisorNeighborhoods.Gamma.MarkedFiber
