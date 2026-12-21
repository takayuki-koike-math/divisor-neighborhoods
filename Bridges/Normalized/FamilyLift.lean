module

public import Bridges.Normalized.JointQuadratic
public import Bridges.Normalized.PeriodChange

/-!
# Strip coordinates for the suspension in §3

Translate the local inverse of the square projection by an integral
period so that its center is the chosen strip representative.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open Set Projection

def shift (t : ℂ) : squareLattice :=
  ⟨t - liftChart (squareProjection t) (squareProjection t), by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change squareProjection (t - liftChart (squareProjection t) (squareProjection t)) = 0
    rw [map_sub, sub_eq_zero]
    exact (square_cover.apply_localInverseAt_of_mem (lift_mem (squareProjection t))).symm⟩

def ell (t : ℂ) :=
  (liftChart (squareProjection t)).transHomeomorph (Homeomorph.addRight (shift t).val)

theorem ell_center (t : ℂ) :
    squareProjection t ∈ (ell t).source ∧ ell t (squareProjection t) = t := by
  refine ⟨lift_mem _, ?_⟩
  change liftChart (squareProjection t) (squareProjection t) +
    (t - liftChart (squareProjection t) (squareProjection t)) = t
  rw [add_comm, sub_add_cancel]

theorem ell_proj (t : ℂ) {a : Square} (h : a ∈ (ell t).source) :
    squareProjection (ell t a) = a := by
  have hs : squareProjection (shift t).val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (shift t).property
  change squareProjection (liftChart (squareProjection t) a + (shift t).val) = a
  rw [map_add, hs, add_zero]
  exact square_cover.apply_localInverseAt_of_mem h

def lift (t : ℂ) (p : ChartSpace annulus) : annulus × (ℂ × ℂ) :=
  (p.1.2, ell t p.1.1, p.2)

theorem lift_open (t : ℂ) (U : Set (ChartSpace annulus)) (ho : IsOpen U)
    (hs : ∀ p ∈ U, p.1.1 ∈ (ell t).source) : IsOpen (lift t '' U) := by
  let e := ((ell t).prod (OpenPartialHomeomorph.refl annulus)).transHomeomorph
    (Homeomorph.prodComm ℂ annulus)
  let f := (e.prod (OpenPartialHomeomorph.refl ℂ)).transHomeomorph
    (Homeomorph.prodAssoc annulus ℂ ℂ)
  exact f.isOpen_image_of_subset_source ho (fun p hp => ⟨⟨hs p hp, trivial⟩, trivial⟩)

theorem strip_lift (a : Square) :
    ∃ t ∈ (MarkedFiber.model 1).strip, squareProjection t = a := by
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective squareLattice a
  let M := MarkedFiber.model 1
  refine ⟨_, M.fundamental_mem (M.base b), ?_⟩
  exact ((MarkedFiber.same_base 1 _ b).mp (M.fundamental (M.base b)).choose_spec.1).trans hb

end DivisorNeighborhoods.Gamma.Family
