module

public import Bridges.TraceLineClass
public import ANNS.ChapterII.ContinuousAtlasSmoothGauge

/-! # From the restricted first Chern class to a smooth flat presentation

Use the kernel statement of ANNS II.3.88 and the smooth isomorphism
criterion of II.3.87 on an open neighborhood. The new frames need not
be holomorphic or unitary. They are used only for the curvature pairing.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterII ANNS.AlgebraicTopology
open CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas BaseMap
attribute [local instance] OrderedCech.has_ext

namespace DivisorNeighborhoods.Trace.RealClass
open ANNS.ChapterIII ComplexTangent Set Filter
open scoped Topology Manifold ContDiff Classical
variable {n : ℕ} {X J : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {U : J → Set X} (L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U)
    (cover : ∀ x, ∃ i, x ∈ U i)

open ANNS.ChapterII.ContinuousAtlas.Smooth
open OrderedCech.Comparison.Trace

private theorem onOpen_smooth (N : Opens X) :
    SmoothTransitions (H n) (X := TopCat.of N) (onSet L cover N) := by
  intro i j x
  let W := ContinuousAtlas.opens (X := TopCat.of N) (onSet L cover (N : Set X)) i ⊓
    ContinuousAtlas.opens (X := TopCat.of N) (onSet L cover (N : Set X)) j
  have hx : x.val.val ∈ U i ∩ U j := x.property
  have h := Patching.real_smooth ((L.hol i j).contMDiffAt
    (((L.isOpen i).inter (L.isOpen j)).mem_nhds hx))
  have hn : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ (fun y : N => L.g i j y.val) x.val :=
    (contMDiffAt_subtype_iff (U := N)).mpr h
  apply ((contMDiffAt_subtype_iff (U := W) (f := fun y : N => L.g i j y.val)).mpr hn
    ).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => onSet_eq L cover N i j y.val y.property.1 y.property.2

private theorem flat_smooth {S : TopCat.{0}} [ChartedSpace (H n) S]
    [IsManifold 𝓘(ℝ,H n) ∞ S] {I : Type} {d : Cocycle I S ℂˣ} (hd : d.IsFlat) :
    SmoothTransitions (H n) d := by
  intro i j x
  apply contMDiffAt_const.congr_of_eventuallyEq
  exact ((hd i j).comp (fun a => a.val)).eventually_eq x

private theorem from_change (N : Opens X) {Y : Set X} (hY : Y ⊆ N)
    {I : Type} {d : Cocycle I N ℂˣ} (hd : d.IsFlat)
    (D : Change d (onSet L cover N) N) (he : D.Compatible)
    (hs : SmoothChange (H n) (X := TopCat.of N) D) :
    Nonempty (SmoothFlatNear L Y) := by
  let V (i : N) := (Subtype.val : N → X) '' D.W i
  have ho (i : N) : IsOpen (V i) := N.isOpenEmbedding'.isOpenMap _ (D.opened i)
  let a (i : N) (x : X) := if h : x ∈ N then (D.ψ i ⟨x,h⟩).val else 1
  have ha (i y : N) : a i y.val = (D.ψ i y).val := dite_eq_left y.property
  refine ⟨⟨N,V,ho,?_,D.r,?_,a,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := D.cover ⟨x,hY hx⟩
    exact mem_iUnion.mpr ⟨i,⟨⟨x,hY hx⟩,hi,rfl⟩⟩
  · rintro i _ ⟨y,hy,rfl⟩
    exact D.right i hy
  · rintro i _ ⟨y,hy,rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := N) (x := y)).mp
    let W : Opens N := ⟨D.W i,D.opened i⟩
    apply (contMDiffAt_subtype_iff (U := W) (x := ⟨y,hy⟩)).mp
    exact (hs i ⟨y,hy⟩).congr_of_eventuallyEq (Eventually.of_forall fun z => ha i z.val)
  · rintro i _ ⟨y,hy,rfl⟩
    rw [ha]
    exact Units.ne_zero _
  · rintro i j _ ⟨y,hy,rfl⟩ hj
    have hy' : y ∈ D.W j := by
      obtain ⟨t,ht,het⟩ := hj
      exact (Subtype.val_injective het : t = y) ▸ ht
    let T : Set N := d.U (D.l i) ∩ d.U (D.l j)
    let z : T := ⟨y,D.left i hy,D.left j hy'⟩
    have ht : IsOpen T := (d.isOpen_U _).inter (d.isOpen_U _)
    refine ⟨(d.transition (D.l i) (D.l j) y).val,?_⟩
    rw [← N.isOpenEmbedding'.map_nhds_eq y, eventually_map,
      ← ht.isOpenEmbedding_subtypeVal.map_nhds_eq z, eventually_map]
    filter_upwards [(hd (D.l i) (D.l j)).eventually_eq z,
      continuous_subtypeVal.continuousAt.eventually ((D.opened i).eventually_mem hy),
      continuous_subtypeVal.continuousAt.eventually ((D.opened j).eventually_mem hy')] with w hw hi hj
    have e := congrArg Units.val (he i j w.val hi hj)
    rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      onSet_eq L cover N _ _ _ (D.right i hi) (D.right j hj)] at e
    rw [ha,ha,← e,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (Units.ne_zero _),one_mul,
      mul_assoc, inv_mul_cancel₀ (Units.ne_zero _),mul_one]
    exact congrArg Units.val hw

variable [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ,H n) ∞ X]

/-- The compact support need not be a manifold. -/
theorem smoothFlatNear_of_complex_zero {Y : Set X} (hk : IsCompact Y)
    (h : letI : CompactSpace Y := isCompact_iff_compactSpace.mp hk
         Sheaf.H.map (coefficient (TopCat.of Y) (fromInteger ℂ 1)) 2
           (chern (X := TopCat.of Y) (onSet L cover Y)) = 0) :
    Nonempty (SmoothFlatNear L Y) := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hk
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : IsManifold 𝓘(ℝ,H n) ∞ X := Gluing.real_manifold (H n) X
  let c := continuousLine L cover
  let b := Sheaf.H.map (coefficient (TopCat.of X) (fromInteger ℂ 1)) 2
    (chern (X := TopCat.of X) c)
  have eq (Z : Set X) [ParacompactSpace Z] :
      pullConstant (incl (X := TopCat.of X) Z) ℂ 2 b =
      Sheaf.H.map (coefficient (TopCat.of Z) (fromInteger ℂ 1)) 2
        (chern (X := TopCat.of Z) (onSet L cover Z)) := by
    unfold b onSet
    rw [pullConstant_coeff]
    exact congrArg (Sheaf.H.map (coefficient (TopCat.of Z) (fromInteger ℂ 1)) 2)
      (pull_chern (incl (X := TopCat.of X) Z) c).symm
  obtain ⟨N,hN,hb⟩ := zero_near (X := TopCat.of X) hk b ((eq Y).trans h)
  let N : Opens X := N
  let : LocallyCompactSpace N := N.isOpenEmbedding'.locallyCompactSpace
  rw [eq (N : Set X)] at hb
  obtain ⟨I,d,hd,he⟩ := (flat_range _).mpr hb
  have e := (chern_eq_iff_gauge d _).mp he
  obtain ⟨D,hD,hs⟩ := (example_3_87_iso (X := TopCat.of N)
    (flat_smooth (S := TopCat.of N) hd) (onOpen_smooth L cover N)).mpr e
  exact from_change L cover N hN hd D hD hs

end DivisorNeighborhoods.Trace.RealClass
