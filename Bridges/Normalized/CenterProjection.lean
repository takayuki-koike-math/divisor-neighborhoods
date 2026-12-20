module

public import Bridges.Normalized.SuspensionTube

/-!
# The elliptic coordinate of the fiber curve

The open tube cuts out the entire zero section over the given parameter.
Its intersection with the zero section is open, nonempty and closed by
compactness. The suspension projection therefore gives the prescribed
bijection with the square elliptic curve.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.MarkedFiber

open ANNS.ChapterIII ComplexGeometry Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {X : Type} [TopologicalSpace X] [T2Space X] {S : TopologicalSpace.Opens ℂ}
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}
    (D : SuspensionCharts X S) (M : TubeMap T (range D.zero)) {U : Set X} {z : Circle}

theorem center_bijective (ho : IsOpen U)
    (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)}) :
    Function.Bijective (fun x : T.curve z => (D.base (M.total z x.val)).1) := by
  let : T2Space K := M.embedding.t2Space
  let : ∀ t, T2Space (F t) := fun t => (T.embedding t).t2Space
  let : ConnectedSpace Square := connectedSpace_iff_univ.mpr
    (SquareCurve.geometry (Y := (univ : Set Square)) ⟨(Homeomorph.Set.univ _).symm⟩).2
  let j := M.total z
  have hj : Topology.IsEmbedding j := M.embedding.comp (T.embedding z)
  have hmem (y : F z) : j y ∈ U ∧ D.projection (j y) = (z : ℂ) := by
    have h : j y ∈ range (M.total z) := mem_range_self y
    rw [he] at h
    exact h
  let p := fun y => (D.base (j y)).1
  obtain ⟨hk,hc⟩ := (T.square z).geometry
  obtain ⟨y,hy⟩ := hc.nonempty
  let t := (D.base (j y)).2
  have ht : (t : ℂ) = z := (hmem y).2
  let g := fun w : Square => D.zero (w,t)
  have hg : Continuous g := D.regular_zero.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hbase (w : Square) : D.base (g w) = (w,t) := D.base_zero _
  have hcurve (v : F z) (hv : v ∈ T.curve z) : g (p v) = j v := by
    obtain ⟨u,hu⟩ := (M.zero _).mpr hv
    change D.zero u = j v at hu
    have hb : D.base (j v) = u := by rw [← hu,D.base_zero]
    have heq : (p v,t) = u := by
      rw [← hb]
      exact Prod.ext rfl (Subtype.ext (ht.trans (hmem v).2.symm))
    exact (congrArg D.zero heq).trans hu
  constructor
  · intro a b hab
    exact Subtype.ext (hj.injective ((hcurve _ a.property).symm.trans
      ((congrArg g hab).trans (hcurve _ b.property))))
  have heq : g ⁻¹' U = g ⁻¹' (j '' T.curve z) := by
    ext u
    constructor
    · intro hu
      have hr : g u ∈ range (M.total z) := by
        rw [he]
        refine ⟨hu,?_⟩
        change ((D.base (g u)).2 : ℂ) = z
        rw [hbase,ht]
      obtain ⟨v,hv⟩ := hr
      exact ⟨v,(M.zero _).mp ⟨(u,t),hv.symm⟩,hv⟩
    · rintro ⟨v,_,hv⟩
      change g u ∈ U
      rw [← hv]
      exact (hmem v).1
  have hclosed : IsClosed (g ⁻¹' U) := by
    rw [heq]
    exact (hk.image hj.continuous).isClosed.preimage hg
  have hne : (g ⁻¹' U).Nonempty := ⟨p y, by
    change g (p y) ∈ U
    rw [hcurve y hy]
    exact (hmem y).1⟩
  have hu : g ⁻¹' U = univ := IsClopen.eq_univ ⟨hclosed,ho.preimage hg⟩ hne
  intro w
  have hm : w ∈ g ⁻¹' U := hu.symm ▸ mem_univ _
  rw [heq] at hm
  obtain ⟨v,hv,hw⟩ := hm
  exact ⟨⟨v,hv⟩,(congrArg (fun x => (D.base x).1) hw).trans (congrArg Prod.fst (hbase w))⟩

end DivisorNeighborhoods.Gamma.MarkedFiber
