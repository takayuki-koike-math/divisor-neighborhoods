module

public import Bridges.Normalized.Generator
public import Bridges.Normalized.Germ
public import Bridges.Normalized.Transverse
public import Bridges.CurveTypeV7

/-!
# Extending the multipliers of a defining system along a smooth curve

Positive order determines the multiplier uniquely by the normal derivatives.
Use the neighborhood retraction of the smooth compact curve to pull these
locally constant multipliers back to open overlaps in the surface. Restricting
to the curve preserves the values in the order condition of ANNS (311).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry Filter Set
open Gamma CurveEquations ANNS.ChapterIV.SmoothCurve
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

theorem hasOrder_of_intrinsic (h : A.Pure 2) {Y : Set X} (hk : IsCompact Y)
    (hs : IsSubmanifold A Y) (hne : Y.Nonempty) {m : ℕ}
    (hm : 0 < m) (ho : intrinsicOrder h Y m) :
    letI := h.charted
    letI := h.complex ∞
    HasOrder Y m := by
  classical
  let := h.charted
  let := h.complex ∞
  obtain ⟨N,hN,hiN,r,hrc,fixr⟩ := curve_retraction h hs hk hne
  obtain ⟨J,_,a,hcov,he⟩ := ho
  choose! t ht using he
  have normal (i j : J) (q : Y) (hi : q.val ∈ (a i).V) (hj : q.val ∈ (a j).V) :
      (a i).normal q = t i j q • (a j).normal q := by
    obtain ⟨hc,g,hg,heq⟩ := ht i j q hi hj
    exact Transverse.normal_transition _ _ q hi hm hc hg heq
  -- Shrink to points projecting back into the same patch.
  let b (i : J) : Transverse Y := {
    V := (a i).V ∩ (N ∩ r ⁻¹' (Subtype.val ⁻¹' (a i).V))
    isOpen := (a i).isOpen.inter (hrc.isOpen_inter_preimage hN
      ((a i).isOpen.preimage continuous_subtypeVal))
    f := (a i).f
    hol := (a i).hol.mono inter_subset_left
    locus := fun x hx => (a i).locus x hx.1
    regular := fun x hx => (a i).regular x hx.1 }
  have covers : Y ⊆ ⋃ i, (b i).V := by
    intro x hx
    obtain ⟨i,hi⟩ := hcov ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨i,hi,hiN hx,?_⟩
    change (r x).val ∈ (a i).V
    rw [show r x = ⟨x,hx⟩ from fixr ⟨x,hx⟩]
    exact hi
  have locally (i j : J) : IsLocallyConstant
      (fun x : ↥((b i).V ∩ (b j).V) => t i j (r x.val)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨hc,g,hg,heq⟩ := ht i j (r x.val) x.property.1.2.2 x.property.2.2.2
    have hcont : Continuous (fun y : ↥((b i).V ∩ (b j).V) => (r y.val).val) :=
      continuous_subtypeVal.comp (hrc.comp_continuous continuous_subtypeVal
        (fun y => y.property.1.2.1))
    filter_upwards [hcont.continuousAt.eventually hg.eventually_nhds,
      hcont.continuousAt.eventually heq.eventually_nhds] with y hy hy'
    have hi : (r y.val).val ∈ (a i).V := y.property.1.2.2
    have hj : (r y.val).val ∈ (a j).V := y.property.2.2.2
    have hne : (a j).normal (r y.val) ≠ 0 := (a j).regular _ hj (r y.val).property
    exact smul_left_injective ℂ hne ((normal i j _ hi hj).symm.trans
      (Transverse.normal_transition _ _ _ hi hm hc hy hy'))
  let S : System Y J (⋃ i, (b i).V) := {
    ambient_isOpen := isOpen_iUnion fun i => (b i).isOpen
    domain := fun i => (b i).V
    isOpen := fun i => (b i).isOpen
    subordinate := fun i => subset_iUnion (fun j => (b j).V) i
    covers := covers
    coord := fun i => (b i).f
    holomorphic := fun i => SurfaceModel.hol (b i)
    zero_iff := fun i x hx => ((b i).locus x hx).symm
    generates := fun i => SurfaceModel.generates (b i)
    transition := fun i j x => t i j (r x)
    locally_constant := locally
    unit_norm := fun i j x hx => (ht i j (r x) hx.1.2.2 hx.2.2.2).1
    cocycle := by
      intro i j l x hx
      have hi : (r x).val ∈ (a i).V := hx.1.1.2.2
      have hj : (r x).val ∈ (a j).V := hx.1.2.2.2
      have hl : (r x).val ∈ (a l).V := hx.2.2.2
      have hne : (a l).normal (r x) ≠ 0 := (a l).regular _ hl (r x).property
      apply smul_left_injective ℂ hne
      dsimp only
      rw [mul_smul,← normal j l _ hj hl,← normal i j _ hi hj,normal i l _ hi hl] }
  refine ⟨J,_,S,?_⟩
  intro i j x hx
  apply (SurfaceModel.order_iff S.toCover i j x hx (t i j (r x)) m).mpr
  rw [show r x = ⟨x,hx.1⟩ from fixr ⟨x,hx.1⟩]
  exact (ht i j ⟨x,hx.1⟩ hx.2.1.1 hx.2.2.1).2

end DivisorNeighborhoods.VersionSeven
