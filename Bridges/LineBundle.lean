module

public import Bridges.Cartier
public import Bridges.Metric

/-!
# The divisor line bundle and canonical section

Coordinates of a section satisfy wᵢ = gᵢⱼ wⱼ. VectorBundleCore changes
coordinates *from* i *to* j, hence the reversed indices below.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}

open Bundle
open scoped Bundle
variable (cover : ∀ x : M, ∃ i, x ∈ W i)

namespace Flat.LineCocycle

def bundle (L : Flat.LineCocycle (E := E) W) (cover : ∀ x : M, ∃ i, x ∈ W i) :
    VectorBundleCore ℂ M ℂ J where
  baseSet := W
  isOpen_baseSet := L.isOpen
  indexAt x := (cover x).choose
  mem_baseSet_at x := (cover x).choose_spec
  coordChange i j x := ContinuousLinearMap.mul ℂ ℂ (L.g j i x)
  coordChange_self i x hx v := by
    have he := L.law i i i x ⟨⟨hx,hx⟩,hx⟩
    have h1 := (mul_right_cancel₀ (L.ne i i x ⟨hx,hx⟩)) (he.trans (one_mul _).symm)
    change L.g i i x * v = v
    rw [h1,one_mul]
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn
      ((L.hol j i).continuousOn.mono (fun _ h => ⟨h.2,h.1⟩))
  coordChange_comp i j k x hx v := by
    change L.g k j x * (L.g j i x * v) = L.g k i x * v
    rw [← mul_assoc,L.law k j i x ⟨⟨hx.2,hx.1.2⟩,hx.1.1⟩]

abbrev Fiber (L : Flat.LineCocycle (E := E) W) (cover : ∀ x : M, ∃ i, x ∈ W i) :=
  (L.bundle cover).Fiber

instance fiberNorm (x : M) : NormedAddCommGroup (L.Fiber cover x) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance fiberModule (x : M) : NormedSpace ℂ (L.Fiber cover x) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

end Flat.LineCocycle

namespace Equations
variable (D : Equations Y L)

def sectionD (D : Equations Y L) (cover : ∀ x : M, ∃ i, x ∈ W i) :
    ∀ y, L.Fiber cover y := fun y => D.w (cover y).choose y

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem zero_set : Y = {x | D.sectionD cover x = 0} := by
  ext x
  exact D.support _ _ (cover x).choose_spec

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem in_frame (i : J) {x : M} (hx : x ∈ W i) :
    (L.bundle cover).localTriv i (⟨x,D.sectionD cover x⟩ : TotalSpace ℂ (L.Fiber cover)) =
    (x,D.w i x) :=
  Prod.ext rfl (D.equation i (cover x).choose x ⟨hx,(cover x).choose_spec⟩).symm

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem section_continuous :
    Continuous (fun x => (⟨x,D.sectionD cover x⟩ : TotalSpace ℂ (L.Fiber cover))) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := cover x
  let e := (L.bundle cover).localTriv i
  apply (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (show W i ∈ 𝓝 x from (L.isOpen i).mem_nhds hi)).mpr
  have h : ContinuousAt (fun y => (y,D.w i y)) x :=
    continuousAt_id.prodMk_nhds ((D.hol i).continuousOn.continuousAt ((L.isOpen i).mem_nhds hi))
  apply h.congr_of_eventuallyEq
  filter_upwards [(L.isOpen i).eventually_mem hi] with y hy
  exact D.in_frame cover i hy

end Equations
end DivisorNeighborhoods
