module

public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterIII.AtlasSheaf
public import Bridges.Cartier

/-!
# Holomorphic sections of the structure sheaf and their scalar realizations
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open TopologicalSpace Set Filter
open scoped Topology Manifold ContDiff nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {U : Opens X} {x : X}

theorem section_holomorphic (h : A.Pure n) (f : A.Ring U) :
    letI := h.charted
    ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ (Atlas.extend f) (U : Set X) := by
  let := h.charted
  intro p hp
  have hg := Atlas.extend_good f hp
  have ha := (Atlas.good_iff (h.admitted p) (h.mem p)).mp hg
  exact (contMDiffAt_iff.mpr ⟨hg.continuousAt,ha.contDiffAt.contDiffWithinAt⟩).contMDiffWithinAt

theorem section_unit_ne (g : (A.Ring U)ˣ) (hx : x ∈ U) :
    Atlas.extend g.val x ≠ 0 := by
  have hu : IsUnit (A.object.value (U := U) ⟨x,hx⟩ g.val) :=
    g.isUnit.map (A.object.value (U := U) ⟨x,hx⟩)
  rw [Atlas.value g.val] at hu
  exact (Atlas.extend_eq g.val ⟨x,hx⟩).symm ▸ hu.ne_zero

/-- Sections of the atlas structure sheaf with invertible quotients.
The cocycle condition will follow from the equalities of functions off
the support. -/
structure HolomorphicFrames (A : ComplexGeometry.Atlas X) (Y : Set X) (J : Type) where
  base : J → Opens X
  cover : ∀ x, ∃ i, x ∈ base i
  localEq : ∀ i, A.Ring (base i)
  ratio : ∀ i j, (A.Ring (base i ⊓ base j))ˣ
  support : ∀ i (p : base i), p.val ∈ Y ↔ (localEq i).val p = 0
  empty_interior : interior Y = ∅
  relation : ∀ i j (p : ↥(base i ⊓ base j)),
    (localEq i).val ⟨p.val,p.property.1⟩ =
      (ratio i j).val.val p * (localEq j).val ⟨p.val,p.property.2⟩

namespace HolomorphicFrames
variable {J : Type} {Y : Set X} (F : HolomorphicFrames A Y J)

def W (i : J) : Set X := F.base i

def w (i : J) : X → ℂ := Atlas.extend (F.localEq i)

def g (i j : J) : X → ℂ := Atlas.extend (F.ratio i j).val

theorem zeros (i : J) (hx : x ∈ F.W i) : x ∈ Y ↔ F.w i x = 0 :=
  (F.support i ⟨x,hx⟩).trans (by rw [w,Atlas.extend_eq (F.localEq i) ⟨x,hx⟩])

theorem nonzero_germ (i : J) (hx : x ∈ F.W i) : ¬∀ᶠ z in 𝓝 x, F.w i z = 0 := by
  intro he
  have hint : x ∈ interior Y := mem_interior_iff_mem_nhds.mpr (by
    filter_upwards [he,(F.base i).isOpen.eventually_mem hx] with z hz hi
    exact (F.zeros i hi).mpr hz)
  rw [F.empty_interior] at hint
  exact hint

theorem equation (i j : J) (hx : x ∈ F.W i ∩ F.W j) :
    F.w i x = F.g i j x * F.w j x := by
  unfold w g
  rw [Atlas.extend_eq (F.localEq i) ⟨x,hx.1⟩,
    Atlas.extend_eq (F.ratio i j).val ⟨x,hx⟩,Atlas.extend_eq (F.localEq j) ⟨x,hx.2⟩]
  exact F.relation i j ⟨x,hx⟩

theorem g_continuous (i j : J) (hx : x ∈ F.W i ∩ F.W j) : ContinuousAt (F.g i j) x :=
  (Atlas.extend_good (F.ratio i j).val hx).continuousAt

theorem law (i j k : J) (hx : x ∈ F.W i ∩ F.W j ∩ F.W k) :
    F.g i j x * F.g j k x = F.g i k x := by
  obtain ⟨⟨hi,hj⟩,hk⟩ := hx
  by_contra h
  have hc := ((F.g_continuous i j ⟨hi,hj⟩).mul
    (F.g_continuous j k ⟨hj,hk⟩)).sub (F.g_continuous i k ⟨hi,hk⟩)
  apply F.nonzero_germ k hk
  filter_upwards [(F.base i).isOpen.eventually_mem hi,(F.base j).isOpen.eventually_mem hj,
    (F.base k).isOpen.eventually_mem hk,hc.eventually_ne (sub_ne_zero.mpr h)] with z h₁ h₂ h₃ hn
  have he := F.equation i k (x := z) ⟨h₁,h₃⟩
  rw [F.equation i j ⟨h₁,h₂⟩,F.equation j k ⟨h₂,h₃⟩,← mul_assoc] at he
  exact (mul_eq_zero.mp (show (F.g i j z * F.g j k z - F.g i k z) * F.w k z = 0 by
    rw [sub_mul,he,sub_self])).resolve_left hn

variable (h : A.Pure n)

def bundle : letI := h.charted
    Flat.LineCocycle (E := H n) F.W :=
  letI := h.charted
  { isOpen := fun i => (F.base i).isOpen
    g := F.g
    hol := fun i j => section_holomorphic h (F.ratio i j).val
    ne := fun i j _ hx => section_unit_ne (F.ratio i j) hx
    law := fun i j k _ hx => F.law i j k hx }

def equations : letI := h.charted
    letI := h.complex ∞
    Equations Y (F.bundle h) :=
  letI := h.charted
  letI := h.complex ∞
  { w := F.w
    hol := fun i => section_holomorphic h (F.localEq i)
    equation := fun i j _ hx => F.equation i j hx
    support := fun i _ hx => F.zeros i hx
    nonzero := fun i _ hx _ => F.nonzero_germ i hx }

end HolomorphicFrames
end DivisorNeighborhoods.Lecture
