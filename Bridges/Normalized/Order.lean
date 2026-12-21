module

public import Bridges.Normalized.Generator
public import Bridges.Normalized.Germ
public import Bridges.Normalized.Transverse

/-!
# The two definitions of order on the suspended elliptic curve

In v7 the multiplier is given as a constant in a germ at each point.
In ANNS IV (311) it is a locally constant function on an ambient overlap.
Use the nonzero normal differentials for uniqueness on the curve, then
the projection of the suspension for the ambient transition functions.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set
open VersionSeven VersionSeven.CurveEquations ANNS.ChapterIV.SmoothCurve
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {C : Set X} {n : ℕ}

/-- The projection used at the beginning of Lemma 3.1, with codomain C. -/
theorem SquareRetraction.projection (h : SquareRetraction A C) :
    ∃ r : X → C, Continuous r ∧ ∀ q : C, r q.val = q := by
  obtain ⟨p,s,hp,hs,hl,rfl⟩ := h
  refine ⟨fun x => ⟨s (p x),mem_range_self _⟩,
    (hs.toEmbedding.embedding.continuous.comp hp.continuous).subtype_mk _,?_⟩
  rintro ⟨_,y,rfl⟩
  exact Subtype.ext (congrArg s (hl y))

theorem SquareRetraction.compact (h : SquareRetraction A C) : IsCompact C := by
  obtain ⟨_,_,_,hs,_,rfl⟩ := h
  exact SquareCurve.geometry ⟨hs.toEmbedding.embedding.toHomeomorph⟩ |>.1

/-- On the curve a positive order transition is determined by the normal
derivatives. The multipliers therefore satisfy the cocycle identity
and are locally constant even on disconnected overlaps. -/
theorem SquareRetraction.hasOrder (k : A.Pure 2) (hr : SquareRetraction A C)
    (hn : 0 < n) (h : intrinsicOrder k C n) :
    letI := k.charted
    letI := k.complex ∞
    HasOrder C n := by
  classical
  let := k.charted
  let := k.complex ∞
  obtain ⟨r,hrc,fixr⟩ := hr.projection
  obtain ⟨J,_,a,hcov,he⟩ := h
  choose! t ht using he
  have normal (i j : J) (q : C) (hi : q.val ∈ (a i).V) (hj : q.val ∈ (a j).V) :
      (a i).normal q = t i j q • (a j).normal q := by
    obtain ⟨hc,g,hg,heq⟩ := ht i j q hi hj
    exact Transverse.normal_transition _ _ q hi hn hc hg heq
  -- Shrink to points projecting back into the same patch.
  let b (i : J) : Transverse C := {
    V := (a i).V ∩ r ⁻¹' (Subtype.val ⁻¹' (a i).V)
    isOpen := (a i).isOpen.inter (((a i).isOpen.preimage continuous_subtypeVal).preimage hrc)
    f := (a i).f
    hol := (a i).hol.mono inter_subset_left
    locus := fun x hx => (a i).locus x hx.1
    regular := fun x hx => (a i).regular x hx.1 }
  have covers : C ⊆ ⋃ i, (b i).V := by
    intro x hx
    obtain ⟨i,hi⟩ := hcov ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    change (r x).val ∈ (a i).V
    rw [show r x = ⟨x,hx⟩ from fixr ⟨x,hx⟩]
    exact hi
  have locally (i j : J) : IsLocallyConstant
      (fun x : ↥((b i).V ∩ (b j).V) => t i j (r x.val)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨hc,g,hg,heq⟩ := ht i j (r x.val) x.property.1.2 x.property.2.2
    have hcont : Continuous (fun y : ↥((b i).V ∩ (b j).V) => (r y.val).val) :=
      continuous_subtypeVal.comp (hrc.comp continuous_subtypeVal)
    filter_upwards [hcont.continuousAt.eventually hg.eventually_nhds,
      hcont.continuousAt.eventually heq.eventually_nhds] with y hy hy'
    have hi : (r y.val).val ∈ (a i).V := y.property.1.2
    have hj : (r y.val).val ∈ (a j).V := y.property.2.2
    have hne : (a j).normal (r y.val) ≠ 0 := (a j).regular _ hj (r y.val).property
    exact smul_left_injective ℂ hne ((normal i j _ hi hj).symm.trans
      (Transverse.normal_transition _ _ _ hi hn hc hy hy'))
  let S : System C J (⋃ i, (b i).V) := {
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
    unit_norm := fun i j x hx => (ht i j (r x) hx.1.2 hx.2.2).1
    cocycle := by
      intro i j l x hx
      have hi : (r x).val ∈ (a i).V := hx.1.1.2
      have hj : (r x).val ∈ (a j).V := hx.1.2.2
      have hl : (r x).val ∈ (a l).V := hx.2.2
      have hne : (a l).normal (r x) ≠ 0 := (a l).regular _ hl (r x).property
      apply smul_left_injective ℂ hne
      dsimp only
      rw [mul_smul,← normal j l _ hj hl,← normal i j _ hi hj,normal i l _ hi hl] }
  refine ⟨J,_,S,?_⟩
  intro i j x hx
  apply (SurfaceModel.order_iff S.toCover i j x hx (t i j (r x)) n).mpr
  rw [show r x = ⟨x,hx.1⟩ from fixr ⟨x,hx.1⟩]
  exact (ht i j ⟨x,hx.1⟩ hx.2.1.1 hx.2.2.1).2

/-- Conversely, restrict the ANNS cover to a finite subcover and use
the very same equations and values of the transition functions. -/
theorem SquareRetraction.intrinsic (k : A.Pure 2) (hr : SquareRetraction A C) :
    letI := k.charted
    letI := k.complex ∞
    HasOrder C n → intrinsicOrder k C n := by
  let := k.charted
  let := k.complex ∞
  rintro ⟨J,Ω,S,hS⟩
  obtain ⟨s,hs⟩ := hr.compact.elim_finite_subcover S.domain S.isOpen S.covers
  refine ⟨↥s,inferInstance,fun i => SurfaceModel.transverse (hr.smooth k) S i.val,?_,?_⟩
  · intro q
    obtain ⟨i,hi,hq⟩ := mem_iUnion₂.mp (hs q.property)
    exact ⟨⟨i,hi⟩,hq⟩
  · intro i j q hi hj
    have hx : q.val ∈ C ∩ (S.domain i.val ∩ S.domain j.val) := ⟨q.property,hi,hj⟩
    exact ⟨_,S.unit_norm i.val j.val q.val hx.2,
      (SurfaceModel.order_iff S.toCover i.val j.val q.val hx _ n).mp (hS _ _ _ hx)⟩

theorem SquareRetraction.order_iff (k : A.Pure 2) (hr : SquareRetraction A C) (hn : 0 < n) :
    letI := k.charted
    letI := k.complex ∞
    intrinsicOrder k C n ↔ HasOrder C n :=
  ⟨hr.hasOrder k hn,hr.intrinsic k⟩

end DivisorNeighborhoods.Gamma
