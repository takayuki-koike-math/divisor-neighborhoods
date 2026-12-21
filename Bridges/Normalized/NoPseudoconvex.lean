module

public import Bridges.AfterTheorem11
public import Bridges.Normalized.GammaClass
public import ANNS.ChapterIII.IntersectionComponents
public import ANNS.ChapterIII.SliceAnalytic
public import ANNS.ChapterIII.VanishingSubspace

/-!
# Applying Theorem 1.1 to the curve of Theorem 1.2

In a Kähler neighborhood, the first-order system gives the flat normal
transitions on the curve. The equality case would therefore give unitary
frames of the divisor line on every relatively compact locally pseudoconvex
domain containing the curve. In those frames the canonical section is an
exactly linear defining system, contradicting class (γ).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve Lecture VersionSeven VersionSeven.CurveEquations
open Set Filter CategoryTheory
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5800

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure 2) {C : Set X}

section Divisor
open Components Intersection Integration

include p in

/-- Use the reduced sum of the irreducible components of the embedded curve. -/
theorem reduced_curve_divisor (hk : IsCompact C) (hs : IsSubmanifold A C)
    (hp : hs.atlas.Pure 1) :
    ∃ D : Weil.Divisor A.object, Weil.Effective D ∧
      (∀ P, D.val P ≠ 0 → D.val P = 1) ∧ supportOf A D = C := by
  have c : Curve A.object C := by
    refine ⟨(atlas_iff A).mpr hs.analytic,hk,?_⟩
    rw [subspace,atlas_vanishing]
    intro y
    let e := hs.closedIso
    have h := hs.atlas.pure_iff.mpr hp (e.inv.val.base y)
    apply Dimension.smooth
    exact h.ofIsoAt e (congrArg (fun f : (A.vanishing C).object ⟶ (A.vanishing C).object =>
      f.val.base y) e.inv_hom_id)
  let h := example_2_31_i A.manifold
  let i := primeOf c A.manifold (A.pure_iff.mpr p)
  let := finite_components c h
  let m : Weil.Component A.object → ℤ := fun P => if P ∈ range i then 1 else 0
  have had : Weil.Admissible m := by
    intro x
    refine ⟨univ,univ_mem,(finite_range i).subset ?_⟩
    intro P hP
    exact by_contra fun h' => hP.1 (ite_eq_right h')
  let D : Weil.Divisor A.object := ⟨m,had⟩
  refine ⟨D,fun P => ?_,fun P hn => ?_,?_⟩
  · change 0 ≤ m P
    unfold m
    split <;> simp
  · change m P = 1
    by_cases hr : P ∈ range i
    · exact ite_eq_left hr
    · exact (hn (ite_eq_right hr)).elim
  ext x
  constructor
  · rintro ⟨P,hP,hx⟩
    have hr : P ∈ range i := by_contra fun h' => hP (ite_eq_right h')
    obtain ⟨Z,rfl⟩ := hr
    exact Z.property.1.2.2 hx
  · intro hx
    obtain ⟨Z,hZ,hx'⟩ := mem_sUnion.mp ((Components.cover h c.analytic).ge hx)
    let z : components A.object C := ⟨Z,hZ⟩
    refine ⟨i z,?_,hx'⟩
    change m (i z) ≠ 0
    rw [show m (i z) = 1 from ite_eq_left (mem_range_self z)]
    exact one_ne_zero

end Divisor


section RestrictedDivisor
open Trace Trace.RealClass

variable (D : Weil.Divisor A.object) (hd : Weil.Effective D) (hk : IsCompact (supportOf A D))
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))

include hk hred hs in
/-- In the unitary frames, divide the equations of the reduced divisor by the
change of frame. The locally constant multipliers hold on full overlaps. -/
theorem flatNeighborhood_of_flatNear (hflat : FlatNear p D hd) :
    letI := p.charted
    FlatNeighborhood (supportOf A D) := by
  let := p.charted
  let := p.complex ∞
  obtain ⟨Ω,hi,h⟩ := hflat
  let := (OnOpen.pure 2 Ω).charted
  let := (OnOpen.pure 2 Ω).complex ∞
  let Y := supportOf A D
  let W := WeilFrames.choose A hd
  let L := W.frames.bundle p
  let e := W.frames.equations p
  obtain ⟨F⟩ := h
  let U : Ω → Set X := fun i => Subtype.val '' F.U i
  have ho (i : Ω) : IsOpen (U i) := Ω.isOpen.isOpenMap_subtypeVal _ (F.isOpen i)
  have hmem (i z : Ω) : z.val ∈ U i ↔ z ∈ F.U i := Subtype.val_injective.mem_set_image
  have hsub (i : Ω) : U i ⊆ W.frames.W (F.i i) := by
    rintro _ ⟨x,hx,rfl⟩
    exact F.sub i hx
  choose f hf he using fun i => descend_equation (F.isOpen i) (F.hol i)
  have hne (i : Ω) : ∀ x ∈ U i, f i x ≠ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [he]
    exact F.ne i x hx
  let a (i : Ω) : Transverse Y := quotient Y (ho i) (e.w (F.i i)) (f i)
    ((e.hol _).mono (hsub i)) (hf i) (hne i) (fun x hx => e.support _ x (hsub i hx))
    (fun _ hx hy => curve_equation_regular p W hk hred hs hy (hsub i hx))
  have hcov : Y ⊆ ⋃ i, U i := by
    intro x hx
    let z : Ω := ⟨x,hi hx⟩
    exact mem_iUnion.mpr ⟨z,(hmem z z).mpr (F.mem z)⟩
  let T (j k : Ω) := Function.extend (Subtype.val : Ω → X) (F.t.toComplex F.U j k) (fun _ => 1)
  have hv (j k z : Ω) : T j k z.val = F.t.toComplex F.U j k z :=
    congrFun (Function.extend_comp Subtype.val_injective _ _) z
  have hl (j k : Ω) : IsLocallyConstant (fun x : ↥(U j ∩ U k) => T j k x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    rintro ⟨_,⟨z,hz,rfl⟩,hk'⟩
    have hh := Ueda.locallyConstant_on_open_eventually_eq _ ((F.isOpen j).inter (F.isOpen k))
      _ (F.t.toComplex_locallyConstant F.U j k) z ⟨hz,(hmem k z).mp hk'⟩
    have hn : ∀ᶠ x in 𝓝 z.val, T j k x = T j k z.val := by
      rw [← Ω.isOpenEmbedding'.map_nhds_eq z,Filter.eventually_map]
      exact hh.mono fun x hx => by rw [hv,hv,hx]
    exact ((continuous_subtypeVal (p := fun x => x ∈ U j ∩ U k)).tendsto ⟨z.val,(hmem j z).mpr hz,hk'⟩).eventually hn
  let t := Ueda.Flat.Cocycle.ofComplex U T
    (by
      rintro j k _ ⟨z,_,rfl⟩ _
      rw [hv]
      exact F.t.toComplex_unit F.U _ _ _)
    hl (by
      rintro j k l _ ⟨z,hz,rfl⟩ hk' hl'
      rw [hv,hv,hv]
      exact F.t.toComplex_law F.U _ _ _ _ ⟨⟨hz,(hmem k z).mp hk'⟩,(hmem l z).mp hl'⟩)
  refine ⟨Ω,a,t,hcov,?_⟩
  rintro j k _ ⟨x,hj,rfl⟩ hk'
  have hx : x ∈ F.U j ∩ F.U k := ⟨hj,(hmem k x).mp hk'⟩
  change e.w (F.i j) x.val / f j x.val =
    t.toComplex U j k x.val * (e.w (F.i k) x.val / f k x.val)
  rw [t.toComplex_on U j k _ ((hmem j x).mpr hj) hk']
  change _ = T j k x.val * _
  symm
  rw [hv,he,he,e.equation _ _ _ ⟨F.sub _ hx.1,F.sub _ hx.2⟩,← mul_div_assoc,
    div_eq_div_iff (F.ne _ _ hx.2) (F.ne _ _ hx.1),mul_right_comm,mul_comm _ (F.a j x),
    F.compatible _ _ x hx]
  change (L.g (F.i j) (F.i k) x.val * F.a k x) * e.w (F.i k) x.val = _
  rw [mul_right_comm]

open ANNS.CousinData ANNS.ChapterII.Transition

include hk hred hs in
/-- Restrict the first-order system to the curve. Differentiating its
transition identities gives the gauge from the divisor frames to the
unitary normal transitions. -/
theorem unitary_of_order_one :
    letI := p.charted
    letI := p.complex ∞
    let W := WeilFrames.choose A hd
    let Y := supportOf A D
    Smooth Y → HasOrder Y 1 →
      UnitaryOnSupport (X := TopCat.of Y) (onSet (W.frames.bundle p) W.cover Y) := by
  let := p.charted
  let := p.complex ∞
  rintro W Y hsm ⟨J,Ω,S,hS⟩
  let a := SurfaceModel.transverse hsm S
  let e := W.frames.equations p
  let L := W.frames.bundle p
  let b (i : X) : Transverse Y :=
    ⟨W.frames.W i,L.isOpen i,e.w i,e.hol i,e.support i,
      fun _ hi hx => curve_equation_regular p W hk hred hs hx hi⟩
  let c := onSet L W.cover Y
  let U (i : J) : Set Y := Subtype.val ⁻¹' S.domain i
  let t := Ueda.Flat.Cocycle.ofComplex U (fun i j x => S.transition i j x.val)
    (fun i j x hi hj => S.unit_norm _ _ _ ⟨hi,hj⟩)
    (fun i j => (S.locally_constant i j).comp_continuous
      (f := fun x : ↥(U i ∩ U j) => (⟨x.val.val,x.property⟩ : ↥(S.domain i ∩ S.domain j)))
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))
    (fun _ _ _ _ hi hj hk' => S.cocycle _ _ _ _ ⟨⟨hi,hj⟩,hk'⟩)
  let d : Cocycle J Y ℂˣ :=
    { U := U
      isOpen_U := fun i => (S.isOpen i).preimage continuous_subtypeVal
      cover := by
        intro q
        obtain ⟨i,hi⟩ := mem_iUnion.mp (S.covers q.property)
        exact ⟨i,hi⟩
      transition := fun i j x => Units.mk0 _ (DivisorNeighborhoods.Flat.flat_ne t i j x)
      continuousOn_transition := by
        intro i j
        apply Units.isEmbedding_val₀.continuousOn_iff.mpr
        exact continuousOn_iff_continuous_domRestrict.mpr
          (t.toComplex_locallyConstant U i j).continuous
      cocycle := by
        intro i j k x hi hj hk'
        apply Units.ext
        exact t.toComplex_law U i j k x ⟨⟨hi,hj⟩,hk'⟩ }
  refine ⟨_,d,?_,?_,fun i j x _ _ => t.toComplex_unit U i j x⟩
  case refine_2 =>
    intro i j
    let lift : ℂ → ℂˣ := fun z => if h : z ≠ 0 then Units.mk0 z h else 1
    have he : (fun x : ↥(d.U i ∩ d.U j) => d.transition i j x) =
        lift ∘ (fun x => t.toComplex U i j x.val) := by
      funext x
      simp only [Function.comp_apply,lift,dite_eq_left
        (DivisorNeighborhoods.Flat.flat_ne t i j x.val)]
      rfl
    rw [he]
    exact (t.toComplex_locallyConstant U i j).comp lift
  choose j hj using d.cover
  choose u hu he using fun q : Y => curve_coordinate_factor p W hk hred q.property
      (i := q.val) (W.mem _) (a (j q)).isOpen (hj q) (a (j q)).f (a (j q)).hol
      (fun z hz hy => ((a (j q)).locus z hz).mp hy)
  let V (q : Y) := interior {x : Y | x.val ∈ W.frames.W q.val ∧ x.val ∈ S.domain (j q) ∧
    ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (u q) x.val ∧
    (a (j q)).normal x = u q x.val • (b q.val).normal x}
  have hcov (q : Y) : q ∈ V q := by
    apply mem_interior_iff_mem_nhds.mpr
    have h1 := (L.isOpen q.val).eventually_mem (W.mem q.val)
    have h2 := (S.isOpen (j q)).eventually_mem (show q.val ∈ S.domain (j q) from hj q)
    have ht := continuous_subtypeVal.tendsto q
    filter_upwards [ht.eventually h1,ht.eventually h2,ht.eventually (hu q),
      ht.eventually (he q).eventually_nhds] with x hi hj' hhol heq
    exact ⟨hi,hj',hhol,(b q.val).normal_mul _ x hi (u q) hhol
      (heq.mono fun z hz => hz.trans (mul_comm _ _))⟩
  have hne (q x : Y) (hx : x ∈ V q) : u q x.val ≠ 0 := by
    obtain ⟨_,hi,_,he'⟩ := interior_subset hx
    intro hz
    apply (a (j q)).regular _ hi x.property
    change (a (j q)).normal x = 0
    rw [he',hz]
    ext z
    rw [smul_apply,smul_eq_mul,zero_mul]
    rfl
  let ψ (q x : Y) := if h : x ∈ V q then Units.mk0 _ (hne q x h) else 1
  have hψ (q x : Y) (hx : x ∈ V q) : (ψ q x).val = u q x.val := by
    rw [show ψ q x = _ from dite_eq_left hx]
    rfl
  let B : Change c d Y :=
    { W := V
      opened := fun _ => isOpen_interior
      cover := fun q => ⟨q,hcov q⟩
      l := Subtype.val
      r := j
      left := fun _ _ hx => (interior_subset hx).1
      right := fun _ _ hx => (interior_subset hx).2.1
      ψ := ψ
      cont := by
        intro i
        apply Units.isEmbedding_val₀.continuousOn_iff.mpr
        apply ContinuousOn.congr (f := fun x : Y => u i x.val) _ (hψ i)
        intro x hx
        exact ((interior_subset hx).2.2.1.continuousAt.comp
          continuous_subtypeVal.continuousAt).continuousWithinAt }
  apply gauge_of_change B
  apply B.compatible_iff.mpr
  intro q r x hq hr
  apply Units.ext
  change (ψ q x).val * (c.transition q.val r.val x).val =
    (d.transition (j q) (j r) x).val * (ψ r x).val
  obtain ⟨h1,h2,_,h3⟩ := interior_subset (show x ∈ V q from hq)
  obtain ⟨k1,k2,_,k3⟩ := interior_subset (show x ∈ V r from hr)
  rw [hψ q x hq,hψ r x hr,onSet_eq L W.cover Y q.val r.val x h1 k1]
  have hxx : x.val ∈ Y ∩ (S.domain (j q) ∩ S.domain (j r)) := ⟨x.property,h2,k2⟩
  obtain ⟨g,hg,heq⟩ := (SurfaceModel.order_iff S.toCover _ _ _ hxx _ 1).mp (hS _ _ _ hxx)
  have ha : (a (j q)).normal x = (d.transition (j q) (j r) x).val • (a (j r)).normal x := by
    change _ = t.toComplex U (j q) (j r) x • _
    rw [t.toComplex_on U (j q) (j r) x h2 k2]
    exact Transverse.normal_transition _ _ x h2 (by decide : 0 < 1)
      (S.unit_norm _ _ _ hxx.2) hg heq
  have hm := ((L.isOpen q.val).inter (L.isOpen r.val)).mem_nhds
    (show x.val ∈ W.frames.W q.val ∩ W.frames.W r.val from ⟨h1,k1⟩)
  have hb : (b q.val).normal x = L.g q.val r.val x.val • (b r.val).normal x :=
    (b r.val).normal_mul (b q.val) x k1 (L.g q.val r.val) ((L.hol _ _).contMDiffAt hm)
      (Filter.eventually_of_mem hm fun z hz => e.equation _ _ _ hz)
  apply smul_left_injective ℂ (show (b r.val).normal x ≠ 0 from (b r.val).regular x.val k1 x.property)
  rw [h3,k3,hb,smul_smul,smul_smul] at ha
  exact ha

open ANNS ANNS.ChapterII
attribute [local instance] OrderedCech.has_ext

variable [ConnectedSpace X]

include hd hk hred hs in
private theorem no_pseudoconvex_divisor (hc : IsConnected (supportOf A D)) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H 2) X}, kX.IsKahler → Smooth (supportOf A D) →
    InfiniteType (supportOf A D) → ¬ FlatNeighborhood (supportOf A D) →
    ¬ HasPseudoconvexNeighborhood p (supportOf A D) := by
  let := p.charted
  let := p.complex ∞
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  intro kX hkX hsm hi hf hpc
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover (supportOf A D)
  have hz := complex_zero_of_unitary (X := TopCat.of (supportOf A D)) c
    (unitary_of_order_one p D hd hk hred hs hsm (hi 0))
  obtain ⟨s⟩ := smoothFlatNear_of_complex_zero (W.frames.bundle p) W.cover hk hz
  have hiff := classBeta_iff_of_smoothFlatNear p D le_rfl hd hk hc hkX s
  exact hf (flatNeighborhood_of_flatNear p D hd hk hred hs (hiff.mpr hpc))

end RestrictedDivisor

/-- In a connected Kähler surface the curve of class (γ) has no relatively
compact locally pseudoconvex domain as in Theorem 1.1. -/
theorem no_pseudoconvex_neighborhood [ConnectedSpace X]
    (hk : IsCompact C) (hc : IsConnected C) (hs : IsSubmanifold A C) (hp : hs.atlas.Pure 1) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H 2) X}, kX.IsKahler → Smooth C →
    InfiniteType C → ¬ FlatNeighborhood C → ¬ Trace.HasPseudoconvexNeighborhood p C := by
  obtain ⟨D,hd,hred,rfl⟩ := reduced_curve_divisor p hk hs hp
  exact no_pseudoconvex_divisor p D hd hk hred hs hc

end DivisorNeighborhoods.Gamma
