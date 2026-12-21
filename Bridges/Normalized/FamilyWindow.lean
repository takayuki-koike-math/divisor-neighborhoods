module

public import Bridges.Normalized.JointQuadratic
public import Bridges.Normalized.PeriodChange

/-!
# The open strip and the two seams of the family in §3

The strip is the one used by ANNS IV.7, now with a varying transverse
polynomial. For the inverse change of sheet we use joint openness on
the disc, without assuming the disc is invariant under that polynomial.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open Filter Set Projection
open scoped Topology

abbrev Raw := annulus × (ℂ × ℂ)

def window : Set Raw := {p | p.2.1 ∈ (MarkedFiber.model 1).strip ∧ p.2.2 ∈ disc}

def Rel (p q : Raw) : Prop :=
  p.1 = q.1 ∧ squareProjection p.2.1 = squareProjection q.2.1 ∧
  Crossing p.2.1 q.2.1 p.2.2 q.2.2 (p.1 : ℂ)

theorem open_window : IsOpen window :=
  ((MarkedFiber.model 1).open_strip.prod (show IsOpen disc from Metric.isOpen_ball)).preimage
    continuous_snd

private theorem upward {U : Set Raw} (ho : IsOpen U) {s : annulus} {a b v : ℂ}
    (hq : (s,b,v) ∈ U) (hv : v ∈ disc) (he : squareProjection a = squareProjection b)
    (hi : b.im = a.im + 1) :
    ∀ᶠ p in 𝓝 ((s,a,poly s v) : Raw), ∃ q ∈ U, Rel p q := by
  let g := fun r : (annulus × ↥disc) × ℂ => ((r.1.1, poly r.1.1 r.1.2.val), r.2)
  let V := {r : (annulus × ↥disc) × ℂ | (r.1.1, r.2 + (b - a), r.1.2.val) ∈ U}
  have hV : IsOpen V := ho.preimage
    (show Continuous (fun r : (annulus × ↥disc) × ℂ =>
      (r.1.1, r.2 + (b - a), r.1.2.val)) by fun_prop)
  have hG : IsOpenMap g := joint_open.prodMap IsOpenMap.id
  have hmem : ((s,poly s v),a) ∈ g '' V :=
    ⟨((s,⟨v,hv⟩),a), by simpa [V] using hq, rfl⟩
  have hc : Continuous (fun p : Raw => ((p.1,p.2.2),p.2.1)) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((hG V hV).mem_nhds hmem)]
    with ⟨s',x,u⟩ h
  obtain ⟨⟨⟨t,w⟩,y⟩,hU,hE⟩ := h
  change ((t,poly t w.val),y) = ((s',u),x) at hE
  obtain ⟨h₁,rfl⟩ := Prod.mk.inj hE
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
  refine ⟨(t,y + (b - a),w.val),hU,rfl,?_,Or.inr (Or.inl ⟨?_,rfl⟩)⟩
  · dsimp only
    rw [map_add,map_sub,he,sub_self,add_zero]
  · simp [hi]

theorem saturation (U : Set Raw) (ho : IsOpen U) (hu : U ⊆ window) :
    IsOpen {p : Raw | p ∈ window ∧ ∃ q ∈ U, Rel p q} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨s,a,u⟩ ⟨hp,⟨t,b,v⟩,hq,he,hb,hc⟩
  change s = t at he
  subst t
  change squareProjection a = squareProjection b at hb
  change Crossing a b u v (s : ℂ) at hc
  change window ∩ {p : Raw | ∃ q ∈ U, Rel p q} ∈ 𝓝 (s,a,u)
  refine inter_mem (open_window.mem_nhds hp) ?_
  have be (x : ℂ) : squareProjection x = squareProjection (x + (b - a)) := by
    rw [map_add,map_sub,hb,sub_self,add_zero]
  rcases hc with ⟨hi,rfl⟩ | ⟨hi,rfl⟩ | ⟨hi,rfl⟩
  · have hm : Continuous (fun p : Raw => (p.1,p.2.1 + (b - a),p.2.2)) := by fun_prop
    filter_upwards [hm.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa using hq))]
      with p h
    exact ⟨_,h,rfl,be _,Or.inl ⟨by simp [hi],rfl⟩⟩
  · exact upward ho hq (hu hq).2 hb hi
  · have hm : Continuous (fun p : Raw => (p.1,p.2.1 + (b - a),poly p.1 p.2.2)) := by
      unfold poly
      fun_prop
    filter_upwards [hm.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa [poly] using hq))]
      with p h
    refine ⟨_,h,rfl,be _,Or.inr (Or.inr ⟨?_,rfl⟩)⟩
    simp only [Complex.add_im,Complex.sub_im]
    linarith

end DivisorNeighborhoods.Gamma.Family
