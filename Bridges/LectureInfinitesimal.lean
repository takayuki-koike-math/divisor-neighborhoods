module

public import Bridges.WeilJet
public import Bridges.WeilThickening

/-!
# The infinitesimal neighborhoods of the reduced analytic subspace

Use the ANNS structure sheaf on the closed subspace, with ideal
I_Y^(k+1). The point-ring isomorphisms take an ambient holomorphic
section to the class of its actual scalar germ and commute with
restriction between the orders.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

namespace Neighborhood
open WeilOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n j k : ℕ} (h : A.Pure n) {Y : Set X} (hy : AnalyticSubset A.object Y)
    {U V : Opens X}

/-- The defining ideal of Y_k. -/
def ideal (A : ComplexGeometry.Atlas X) (Y : Set X) (k : ℕ) : DefiningIdeal A.object :=
  power (vanishing A.object Y) (k+1)

theorem support (hy : AnalyticSubset A.object Y) (k : ℕ) : (ideal A Y k).support = Y :=
  (power_support _ (Nat.succ_pos k)).trans (support_vanishing hy)

def pt (hy : AnalyticSubset A.object Y) (k : ℕ) (y : Y) : (ideal A Y k).base :=
  ⟨y.val,by rw [support hy]; exact y.property⟩

def back (hy : AnalyticSubset A.object Y) (k : ℕ) (y : (ideal A Y k).base) : Y :=
  ⟨y.val,(support hy k).le y.property⟩

def slice (Y : Set X) (V : Opens X) : Opens Y :=
  ⟨Subtype.val ⁻¹' (V : Set X),V.isOpen.preimage continuous_subtypeVal⟩

abbrev Ring (A : ComplexGeometry.Atlas X) (Y : Set X) (k : ℕ) (V : Opens X) :=
  ↥((ideal A Y k).ring ((ideal A Y k).pre V))

def point (hy : AnalyticSubset A.object Y) (k : ℕ) (y : Y) :
    letI := h.charted
    (ideal A Y k).Q (pt hy k y) ≃+* Formal.PointRing (E := H n) Y k y :=
  letI := h.charted
  Ideal.quotientEquiv _ _ (LocalToJet.equiv h y.val) (LocalToJet.center_power h Y y.val (k+1)).symm

theorem point_mk (k : ℕ) (y : Y) (z : LocalRing A.object y.val) :
    letI := h.charted
    point h hy k y (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (LocalToJet.equiv h y.val z) := by
  let := h.charted
  exact Ideal.quotientEquiv_mk _ _ _ _ _

theorem point_section (k : ℕ) (y : Y) (hu : y.val ∈ U) (f : A.Ring U) :
    letI := h.charted
    point h hy k y ((ideal A Y k).proj (pt hy k y) hu f) =
      Ideal.Quotient.mk _ (LocalToJet.scalar h hu f) := by
  let := h.charted
  rw [← LocalToJet.equiv_germ]
  exact point_mk h hy k y (germAt A.object hu f)

theorem le (a : j ≤ k) :
    ∀ V, (ideal A Y k).onOpen V ≤ (ideal A Y j).onOpen V :=
  (powers_iff _ _ _ _).mpr fun _ => Ideal.pow_le_pow_right (Nat.succ_le_succ a)

theorem point_truncate (a : j ≤ k) (y : Y) (s : (ideal A Y k).Q (pt hy k y)) :
    letI := h.charted
    Formal.pointTruncate Y a y (point h hy k y s) =
      point h hy j y (Ideal.Quotient.factor
        ((inclusion_iff _ _).mp (le (A := A) (Y := Y) a) y.val) s) := by
  let := h.charted
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact (congrArg (Formal.pointTruncate Y a y) (point_mk h hy k y z)).trans
    (point_mk h hy j y z).symm

def stalk (hy : AnalyticSubset A.object Y) (k : ℕ) (y : Y) :
    letI := h.charted
    LocalRing (ideal A Y k).object (pt hy k y) ≃+* Formal.PointRing (E := H n) Y k y :=
  letI := h.charted
  ((ideal A Y k).stalkQuotient (pt hy k y)).symm.trans (point h hy k y)

theorem stalk_germ (k : ℕ) (y : Y) (z : LocalRing A.object y.val) :
    letI := h.charted
    stalk h hy k y ((ideal A Y k).germRestrict (pt hy k y) z) =
      Ideal.Quotient.mk _ (LocalToJet.equiv h y.val z) := by
  let := h.charted
  have he := ((ideal A Y k).stalkQuotient (pt hy k y)).symm_apply_apply
    (Ideal.Quotient.mk _ z)
  exact (congrArg (point h hy k y) he).trans (point_mk h hy k y z)

theorem stalk_truncate (a : j ≤ k) (y : Y) (s : LocalRing (ideal A Y k).object (pt hy k y)) :
    letI := h.charted
    Formal.pointTruncate Y a y (stalk h hy k y s) =
      stalk h hy j y (pullStalk (le (A := A) (Y := Y) a) (pt hy j y) s) := by
  let := h.charted
  obtain ⟨z,rfl⟩ := (ideal A Y k).germRestrict_surjective (pt hy k y) s
  have e := pullStalk_germ (le (A := A) (Y := Y) a) (pt hy j y) z
  rw [stalk_germ]
  let := h.complex ∞
  rw [Formal.pointTruncate_mk]
  exact (congrArg (stalk h hy j y) e).trans (stalk_germ h hy j y z) |>.symm

end Neighborhood
end DivisorNeighborhoods.Lecture
