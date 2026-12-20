module

public import Bridges.Normalized.FamilyQuotient

/-!
# The fibers of the suspension over the annulus in §3

On setting the parameter equal to a constant, the topology induced from the
threefold is the quotient topology of the ANNS IV.7 suspension on the same disc.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open Set Topology

def param : Total → annulus :=
  Quotient.lift (s := relation) (fun p : ↥window => p.val.1)
    (fun _ _ h => (show Rel _ _ from h).1)

theorem continuous_param : Continuous param :=
  quotient.continuous_iff.mpr continuous_subtypeVal.fst

theorem param_point {p : Raw} (hp : p ∈ window) : param (point p) = p.1 := by
  rw [point_of hp]
  rfl

def sliceMap (s : annulus) : (data s).Surface → {x : Total // param x = s} :=
  Quotient.lift (s := (data s).relation)
    (fun p => ⟨proj ⟨(s,p.val),(mem_window s _).mpr p.property⟩,rfl⟩)
    (fun _ _ h => Subtype.ext ((proj_eq _ _).mpr ((rel_iff _ _).mpr ⟨rfl,h⟩)))

theorem slice_homeo (s : annulus) : IsHomeomorph (sliceMap s) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (data s).quotient.continuous_iff.mpr
    have hc : Continuous (fun p : (data s).window =>
        (⟨(s,p.val),(mem_window s _).mpr p.property⟩ : ↥window)) :=
      (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
    exact (quotient.continuous.comp hc).subtype_mk _
  · intro U hU
    let V := Subtype.val '' ((data s).proj ⁻¹' U)
    have hV : IsOpen V := (data s).open_window.isOpenMap_subtypeVal _
      (hU.preimage (data s).continuous_proj)
    have he : sliceMap s '' U =
        Subtype.val ⁻¹' (proj '' ((fun t : ↥window => t.val.2) ⁻¹' V)) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨p,rfl⟩ := (data s).onto y
        exact ⟨⟨(s,p.val),(mem_window s _).mpr p.property⟩,⟨p,hy,rfl⟩,rfl⟩
      · rintro ⟨⟨⟨t,w⟩,hw⟩,⟨p,hp,he⟩,h⟩
        have ht : t = s := (congrArg param h).trans x.property
        change p.val = w at he
        subst t w
        exact ⟨(data s).proj p,hp,Subtype.ext h⟩
    rw [he]
    exact (open_proj _ (hV.preimage continuous_subtypeVal.snd)).preimage continuous_subtypeVal
  · intro x y h
    obtain ⟨p,rfl⟩ := (data s).onto x
    obtain ⟨q,rfl⟩ := (data s).onto y
    have he : proj ⟨(s,p.val),(mem_window s _).mpr p.property⟩ =
        proj ⟨(s,q.val),(mem_window s _).mpr q.property⟩ := congrArg Subtype.val h
    exact ((data s).proj_eq p q).mpr ((rel_iff _ _).mp ((proj_eq _ _).mp he)).2
  · rintro ⟨x,hx⟩
    obtain ⟨⟨⟨t,w⟩,hw⟩,rfl⟩ := onto x
    change t = s at hx
    subst t
    exact ⟨(data s).proj ⟨w,(mem_window s w).mp hw⟩,rfl⟩

/-- The ANNS suspension with multiplier `s` identifies with the entire fiber. -/
def slice (s : annulus) : (data s).Surface ≃ₜ {x : Total // param x = s} :=
  (slice_homeo s).homeomorph (sliceMap s)

theorem slice_point (s : annulus) (p : ℂ × ℂ) (hp : p ∈ (data s).window) :
    (slice s ((data s).point p)).val = point (s,p) := by
  rw [(data s).point_of hp,point_of ((mem_window s p).mpr hp)]
  rfl

end DivisorNeighborhoods.Gamma.Family
