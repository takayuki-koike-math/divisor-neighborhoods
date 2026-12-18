module

public import Bridges.JetOrder

/-!
# Units in finite-order sections and their numerical values

A lift of a unit on Y is a unit at each finite order. We construct
the local inverse where an ambient representative is nonzero.
Equality from numerical values is only used in order zero.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Assembly
open Filter TopologicalSpace Set Ueda Flat.CenterGenerator
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace UnitJet
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    {Y : Set X} {U : Opens Y} {k : ℕ}

theorem point_unit (s : Formal.Section (E := E) Y k U) (p : U) :
    IsUnit (s.val p) ↔ Formal.pointValue Y k p.val (s.val p) ≠ 0 := by
  refine ⟨fun h => (h.map _).ne_zero,?_⟩
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (s.val p)
  rw [← hz,Formal.pointValue_mk]
  exact fun h => (isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ,E) p.val.val z h).map _

theorem reciprocal (s : Formal.Section (E := E) Y k U)
    (hu : ∀ p, IsUnit (s.val p)) (p : U) :
    ∃ (D : Opens Y) (_ : p.val ∈ D) (i : D ≤ U)
      (B : Formal.Representative (E := E) Y D),
      ∀ q : D, Formal.representativeValue B k q * s.val ⟨q.val,i q.property⟩ = 1 := by
  obtain ⟨A⟩ := s.exists_nearRepresentative p
  have hne : A.func p.val ≠ 0 := by
    rw [← A.function_eq p.val ⟨p.val.property,A.point_mem⟩,
      Formal.sectionFunction_at Y k U s p]
    exact (point_unit s p).mp (hu p)
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp
    ((A.holomorphic.continuousOn.continuousAt (A.isOpen.mem_nhds A.point_mem)).eventually_ne hne)
  let V := A.domain ∩ W
  have hv : IsOpen V := A.isOpen.inter ho
  let D : Opens Y := Conormal.centerOpen Y V hv
  have i : D ≤ U := fun z hz => A.trace_subset z.val ⟨z.property,hz.1⟩
  let B : Formal.Representative (E := E) Y D :=
    ⟨V,hv,fun q => q.property,fun x => (A.func x)⁻¹,
      (A.holomorphic.mono inter_subset_left).inv₀ (fun _ hy => hw hy.2)⟩
  refine ⟨D,⟨A.point_mem,hx⟩,i,B,?_⟩
  intro q
  have e := A.represents q.val.val ⟨q.val.property,q.property.1⟩
  rw [← e,Formal.representativeValue,← map_mul]
  refine (congrArg (Ideal.Quotient.mk _) ?_).trans (map_one _)
  apply Subtype.ext
  change (↑(fun z => (A.func z)⁻¹ * A.func z) : Germ (𝓝ˢ ({q.val.val} : Set X)) ℂ) =
    ↑(fun _ : X => (1 : ℂ))
  rw [Germ.coe_eq,nhdsSet_singleton]
  filter_upwards [ho.eventually_mem q.property.2] with z hz
  exact inv_mul_cancel₀ (hw hz)

theorem unit_iff (s : Formal.Section (E := E) Y k U) :
    IsUnit s ↔ ∀ p : U, Formal.pointValue Y k p.val (s.val p) ≠ 0 := by
  refine ⟨fun hs p => (point_unit s p).mp (hs.map (Formal.evaluation Y k U p)),?_⟩
  intro h
  have hu := fun p => (point_unit s p).mpr (h p)
  refine isUnit_iff_exists_inv.mpr ⟨⟨fun p => (hu p).unit.inv,?_⟩,?_⟩
  · intro p
    obtain ⟨D,hp,i,B,hB⟩ := reciprocal s hu p
    refine ⟨D,hp,CategoryTheory.homOfLE i,B,?_⟩
    funext q
    let z : U := ⟨q.val,i q.property⟩
    exact (hu z).mul_left_inj.mp ((hB q).trans (hu z).unit.inv_val.symm)
  exact Subtype.ext (funext fun p => (hu p).unit.val_inv)

theorem truncate_unit (s : Formal.Section (E := E) Y k U) {j : ℕ} (a : j ≤ k) :
    IsUnit (Formal.truncate Y a U s) ↔ IsUnit s := by
  rw [unit_iff,unit_iff]
  exact forall_congr' fun p => iff_of_eq (congrArg (· ≠ 0)
    (Formal.pointValue_truncate Y a p.val (s.val p)))

variable {ι : Type} {W : ι → Set X} {L : Flat.LineCocycle (E := E) W}

/-- A unit zero-jet family gives the actual reduced center generator.
This direction uses no choice of compatible lifts to higher orders. -/
theorem center_of_zero (u : ∀ i, Formal.Section (E := E) Y 0 (chart Y L i))
    (hu : ∀ i, IsUnit (u i))
    (he : ∀ i j (p : Y) (hi : p ∈ chart Y L i) (hj : p ∈ chart Y L j),
      (u i).val ⟨p,hi⟩ =
        Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ,E) Y (p : X) ^ (0+1))
          (transitionUnit Y L i j p hi hj).val * (u j).val ⟨p,hj⟩) :
    ∃ τ : Flat.CenterGenerator Y L, ∀ i, τ.coeff i = u i := by
  let a i := Formal.sectionFunction Y 0 (chart Y L i) (u i)
  have ha (i) (p : Y) (hp : p ∈ chart Y L i) :
      a i p = Formal.pointValue Y 0 p ((u i).val ⟨p,hp⟩) :=
    Formal.sectionFunction_at Y 0 (chart Y L i) (u i) ⟨p,hp⟩
  have hol (i) : LocallyHolomorphicOnSubset 𝓘(ℂ,E) (Y ∩ W i) (a i) := by
    intro x hx
    have H : x ∈ ambientCenterRegion Y (chart Y L i) := ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    obtain ⟨V,hV,hxV,f,hf,eq⟩ := Formal.sectionFunction_holomorphic Y 0 _ (u i) x H
    exact ⟨V,hV,hxV,f,hf,fun y hy => eq ⟨⟨⟨y,hy.1.1⟩,hy.1.2,rfl⟩,hy.2⟩⟩
  have nz (i) (x) (hx : x ∈ Y ∩ W i) : a i x ≠ 0 :=
    (ha i ⟨x,hx.1⟩ hx.2).symm ▸ (unit_iff (u i)).mp (hu i) ⟨⟨x,hx.1⟩,hx.2⟩
  have eq (i j) (p : Y) (hi : p.val ∈ W i) (hj : p.val ∈ W j) :
      a i p = L.g i j p * a j p := by
    rw [ha i p hi,ha j p hj,he i j p hi hj,map_mul,Formal.pointValue_mk]
    rfl
  let τ : Flat.CenterGenerator Y L := ⟨a,hol,nz,eq⟩
  refine ⟨τ,fun i => Formal.zeroJet_eq_of_values _ _ _ _ ?_⟩
  intro p
  exact (τ.coeff_value i p).trans (ha i p.val p.property)

end UnitJet
end DivisorNeighborhoods.Assembly
