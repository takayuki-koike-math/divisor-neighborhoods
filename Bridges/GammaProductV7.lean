module

public import Bridges.GammaSubmersionV7
public import ANNS.ChapterIII.ProductDescent
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Algebra.Module.ZLattice.Basic
public import ANNS.ChapterIII.LiftImmersion
public import ANNS.ChapterIII.ComplexLineAtlas
public import ANNS.ChapterIII.ChartFromInverse
public import ANNS.ChapterIII.SliceDivision

/-!
# The product divisor and the open fibers in §3 of v7

Use the given product structure on the curve family to vary the
parameter while fixing the elliptic coordinate. The open tube fibers
inherit their complex structures from the level sets of π. Slice
division gives the overlap units of the divisor line bundle.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

namespace Projection

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {Y : Set X} {P : X → ℂ}

/-- The periods of the elliptic curve in §3 span the integral
lattice of the real basis (1,i). -/
theorem square_discrete : DiscreteTopology squareLattice := by
  have he : ({1,Complex.I} : Set ℂ) = Set.range Complex.basisOneI := by
    rw [Complex.coe_basisOneI]
    ext z
    constructor
    · rintro (rfl|hz)
      · exact ⟨0,rfl⟩
      · exact ⟨1,show Complex.I = z from hz.symm⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [squareLattice,he,← Submodule.span_int_eq_addSubgroupClosure]
  infer_instance

abbrev squareProjection := QuotientAddGroup.mk' squareLattice

theorem square_cover : IsLocalHomeomorph (squareProjection : ℂ → Square) := by
  let := square_discrete
  exact (squareLattice.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isLocalHomeomorph

def liftPoint (p : Square) := (QuotientAddGroup.mk'_surjective squareLattice p).choose

def liftChart (p : Square) := square_cover.localInverseAt (liftPoint p)

theorem lift_mem (p : Square) : p ∈ (liftChart p).source := by
  have he : squareProjection (liftPoint p) = p :=
    (QuotientAddGroup.mk'_surjective squareLattice p).choose_spec
  have hm : squareProjection (liftPoint p) ∈ (liftChart p).source :=
    square_cover.apply_self_mem_localInverseAt_source
  rwa [he] at hm

/-- Two lifts on an overlap differ locally by a translation. -/
theorem translations (p q : Square) :
    Atlas.Descent.Compatible Atlas.line (liftChart p) (liftChart q) := by
  intro x hx
  let a := liftChart p
  let b := liftChart q
  let d := b x - a x
  have hb : squareProjection (b x) = x := square_cover.apply_localInverseAt_of_mem hx.2
  have ha : squareProjection (a x) = x := square_cover.apply_localInverseAt_of_mem hx.1
  have hd : squareProjection d = 0 := by unfold d; rw [map_sub,hb,ha,sub_self]
  have hh : ContinuousAt (fun z : ℂ => z + d) (a x) := continuousAt_id.add continuousAt_const
  have hm : a x + d ∈ b.target := by unfold d; rw [add_comm,sub_add_cancel]; exact b.map_source hx.2
  have hs : (a.symm : ℂ → Square) = squareProjection := square_cover.localInverseAt_symm _
  have ht : (b.symm : ℂ → Square) = squareProjection := square_cover.localInverseAt_symm _
  apply Atlas.line_iff.mpr
  apply Atlas.line_good.mpr
  apply (show AnalyticAt ℂ (fun z : ℂ => z + d) (a x) from analyticAt_id.add analyticAt_const).congr
  filter_upwards [hh.eventually (b.open_target.eventually_mem hm)] with z hz
  have h := b.right_inv hz
  rw [ht,map_add,hd,add_zero] at h
  change z + d = b (a.symm z)
  rw [hs,h]

/-- The atlas on E obtained by descent from the complex line. -/
def squareAtlas : Atlas Square :=
  Atlas.Descent.atlas Atlas.line liftChart lift_mem translations

theorem square_pure : squareAtlas.Pure 1 := fun _ => rfl

variable {S : TopologicalSpace.Opens ℂ} {hs : IsSubmanifold A Y}

/-- The product of the elliptic curve with the parameter annulus as
in v7, lines 829–832. Only the openness of S enters these charts. -/
abbrev curveFamily (S : TopologicalSpace.Opens ℂ) :=
  squareAtlas.prod (Atlas.line.openAtlas S)

theorem curve_pure (e : hs.atlas.Biholo (curveFamily S)) : hs.atlas.Pure 2 :=
  fun y => (e.dim_eq y).trans
    ((Atlas.prod_pure square_pure (Atlas.open_pure Atlas.line_pure S)) (e.e y))

/-- Fix the point of E in the product and vary the second coordinate.
Extend the local section arbitrarily outside S. -/
theorem product_sections (e : hs.atlas.Biholo (curveFamily S))
    (hπ : ∀ y : Y, P y = ((e.e y).2 : ℂ)) :
    ParameterSections hs (curve_pure e) P := by
  intro y
  let p := (e.e y).1
  let v := (e.e y).2
  let t : ℂ → S := fun z => if h : z ∈ S then ⟨z,h⟩ else v
  have hm : P y ∈ S := by rw [hπ]; exact v.property
  have hval : (Subtype.val ∘ t) =ᶠ[𝓝 (P y)] id := by
    filter_upwards [S.isOpen.eventually_mem hm] with z hz
    change z ∈ S at hz
    simp only [Function.comp_apply,t,dite_eq_left hz,id_eq]
  have ht : Atlas.line.RegularAt (Atlas.line.openAtlas S) t (P y) :=
    (Atlas.to_open_iff S t).mpr ((Atlas.identity Atlas.line _).congr hval.symm)
  have hc : Atlas.line.RegularAt squareAtlas (fun _ => p) (P y) :=
    (Atlas.regularAt_iff (squareAtlas.admits_chart p) (squareAtlas.mem p)).mpr
      ⟨continuousAt_const,fun _ => Atlas.good_const _⟩
  let r : ℂ → Y := fun z => e.e.symm (p,t z)
  have hr : Atlas.line.RegularAt hs.atlas r (P y) :=
    (e.inv _).comp (hc.pair ht)
  have hy : r (P y) = y := by
    have ht' : t (P y) = v := Subtype.ext (hval.eq_of_nhds.trans (hπ y))
    unfold r
    rw [ht']
    exact e.e.symm_apply_apply y
  refine ⟨r,hy,hr.1,?_,?_⟩
  · let a := curve_pure e
    have hx : r (P y) ∈ (a.coord y).source := by rw [hy]; exact a.mem y
    have hg := (Atlas.regularAt_iff (a.admitted y) hx).mp hr
    exact (analyticAt_pi_iff (f := fun i z => a.coord y (r z) i)).mpr
      (fun i => Atlas.line_good.mp (hg.2 i))
  · filter_upwards [hval] with z hz
    rw [hπ]
    unfold r
    rw [e.e.apply_symm_apply]
    exact hz

/-- For π⁻¹(λ) use the last coordinate of the submersion chart,
translating the two free coordinates to center the chart. -/
theorem levelFrame (h : A.Pure 3) (hp : ∀ x, A.Good P x) (hx : Submersive h P)
    (t : ℂ) (x : P ⁻¹' {t}) : Nonempty (Slice.Frame A x 2 1) := by
  obtain ⟨c,hc,ha,_,hπ⟩ := parameter h isOpen_univ hp hx (mem_univ x.val)
  refine ⟨⟨c.trans (Atlas.translate (c x)),Atlas.admits_shift hc _,⟨ha,trivial⟩,
    show c x - c x = 0 from sub_self _,?_⟩⟩
  intro z hz
  have h₀ : P x.val = t := x.property
  have he : (c z - c x) 2 = P z - t := by
    rw [Pi.sub_apply,hπ _ hz.1,hπ _ ha,h₀,sub_self,sub_zero]
  constructor
  · intro hu
    funext i
    fin_cases i
    change (c z - c x) 2 = 0
    rw [he,sub_eq_zero]
    exact hu
  · intro hu
    have hv : (c z - c x) 2 = 0 := congrFun hu 0
    exact sub_eq_zero.mp (he.symm.trans hv)

/-- The ANNS atlas on the fiber, with its inclusion of rank two. -/
theorem level (h : A.Pure 3) (hp : ∀ x, A.Good P x) (hx : Submersive h P) (t : ℂ) :
    ∃ s : IsSubmanifold A (P ⁻¹' {t}), s.atlas.Pure 2 ∧ s.atlas.Immersion A Subtype.val := by
  have hf := levelFrame h hp hx t
  have hcont : Continuous P := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have s : IsSubmanifold A (P ⁻¹' {t}) :=
    ⟨isClosed_singleton.preimage hcont,fun x => ⟨2,1,hf x⟩⟩
  refine ⟨s,?_,?_⟩
  · intro x
    obtain ⟨a⟩ := hf x
    exact (s.dimension_eq a a.here).1
  · intro x
    obtain ⟨a⟩ := hf x
    apply (Atlas.immersionAt_iff (s.inclusion x) (s.admits a) a.admitted a.here a.mem).mpr
    change Function.Injective (fderiv ℂ (a.inner.coord a.outer Subtype.val) (a.chart x))
    rw [(a.coord_inclusion a.here).fderiv_eq,(Slice.incl 2 1).hasFDerivAt.fderiv]
    exact Slice.injective 2 1

/-- The open tube fiber in lines 864–871 inherits its complex
structure from the level set. Only the topological embedding and
the specified open part of the level set are used. -/
theorem openFiber (h : A.Pure 3) (hp : ∀ x, A.Good P x) (hx : Submersive h P)
    {Z : Type} [TopologicalSpace Z] {j : Z → X} (hj : Topology.IsEmbedding j)
    {U : Set X} (ho : IsOpen U) {t : ℂ} (he : range j = U ∩ P ⁻¹' {t}) :
    ∃ B : Atlas Z, ∃ k : B.Pure 2, B.Regular A j ∧ Immersive k h j := by
  obtain ⟨s,hs,hi⟩ := level h hp hx t
  have hmem (z : Z) : j z ∈ P ⁻¹' {t} := by
    have hz : j z ∈ range j := mem_range_self _
    rw [he] at hz
    exact hz.2
  let i := codRestrict j (P ⁻¹' {t}) hmem
  have ha : Topology.IsOpenEmbedding i := by
    refine ⟨hj.codRestrict _ hmem,?_⟩
    have he' : range i = Subtype.val ⁻¹' U := by
      unfold i
      rw [range_codRestrict,he]
      ext x
      exact and_iff_left x.property
    rw [he']
    exact ho.preimage continuous_subtypeVal
  let B := Atlas.Lift.atlas s.atlas ha.isLocalHomeomorph
  have k : B.Pure 2 := Atlas.Lift.pure s.atlas ha.isLocalHomeomorph hs
  have hm : B.Immersion A j :=
    hi.comp (Atlas.Lift.immersion s.atlas ha.isLocalHomeomorph)
  refine ⟨B,k,hm.regular,?_⟩
  exact fun u => (Atlas.immersionAt_iff (hm.regular u) (k.admitted u) (h.admitted (j u))
    (k.mem u) (h.mem (j u))).mp (hm u)

/-- The last coordinate of a divisor slice generates the local
vanishing ideal by ANNS III.2.8(i). Use the equation 1 off the divisor. -/
structure DefiningPatch (A : Atlas X) (Y : Set X) where
  U : TopologicalSpace.Opens X
  w : X → ℂ
  good : ∀ x ∈ U, A.Good w x
  zeros : ∀ x ∈ U, x ∈ Y ↔ w x = 0
  divide : ∀ x ∈ U, ∀ f : X → ℂ, A.Good f x →
    (∀ᶠ y in 𝓝 x, y ∈ Y → f y = 0) →
    ∃ c : X → ℂ, ∀ᶠ y in 𝓝 x, A.Good c y ∧ f y = c y * w y

theorem divisorFrame (h : A.Pure 3) (hy : hs.atlas.Pure 2) (p : Y) :
    Nonempty (Slice.Frame A p 2 1) := by
  obtain ⟨m,r,⟨a⟩⟩ := hs.local_model p
  have hm := (hs.dimension_eq a a.here).1
  have hr := a.dimension
  rw [hy] at hm
  rw [h] at hr
  have hr' : r = 1 := by omega
  subst m r
  exact ⟨a⟩

theorem divisor_empty_interior (h : A.Pure 3) (hy : hs.atlas.Pure 2) :
    interior Y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a⟩ := divisorFrame h hy ⟨x,interior_subset hx⟩
  have ha : x ∈ a.e.source := a.mem
  have hz : (Slice.last 2 1 : H 3 → H 1) =ᶠ[𝓝 (a.e x)] fun _ => 0 := by
    filter_upwards [a.e.open_target.eventually_mem (a.e.map_source ha),
      (a.e.tendsto_symm ha).eventually (mem_interior_iff_mem_nhds.mp hx)] with z hu hv
    have he := (a.locus _ (a.e.map_target hu)).mp hv
    rwa [a.e.right_inv hu] at he
  have hz' := hz.fderiv_eq (𝕜 := ℂ)
  rw [(Slice.last 2 1).hasFDerivAt.fderiv,fderiv_const_apply] at hz'
  obtain ⟨v,hv⟩ := Slice.surjective 2 1 (fun _ => 1)
  rw [hz'] at hv
  exact zero_ne_one (congrFun hv 0)

theorem patch_exists (h : A.Pure 3) (hy : hs.atlas.Pure 2) (x : X) :
    ∃ a : DefiningPatch A Y, x ∈ a.U := by
  by_cases hx : x ∈ Y
  · obtain ⟨a⟩ := divisorFrame h hy ⟨x,hx⟩
    refine ⟨⟨a.domain,fun y => Slice.last 2 1 (a.e y) 0,?_,?_,?_⟩,a.mem⟩
    · intro y hu
      exact (Atlas.good_pi.mp ((Atlas.good_chart a.admitted hu).postcomp
        ((Slice.last 2 1).analyticAt _))) 0
    · intro y hu
      rw [a.locus _ hu]
      exact ⟨fun he => congrFun he 0,fun he => funext fun i => by fin_cases i; exact he⟩
    · intro y hu f hf hz
      obtain ⟨c,hc⟩ := a.divide hu hf hz
      refine ⟨c 0,?_⟩
      filter_upwards [hc] with z hz'
      exact ⟨hz'.1 0,by simpa only [Fin.sum_univ_one] using hz'.2⟩
  · refine ⟨⟨⟨Yᶜ,hs.closed.isOpen_compl⟩,fun _ => 1,fun _ _ => Atlas.good_const 1,?_,?_⟩,hx⟩
    · intro y hu
      exact iff_of_false hu one_ne_zero
    · intro y _ f hf _
      refine ⟨f,?_⟩
      filter_upwards [hf.near] with z hz
      exact ⟨hz,(mul_one _).symm⟩

namespace DefiningPatch

variable (a b : DefiningPatch A Y) {x : X}

/-- The local holomorphic quotient is obtained by division, including
at a point of the common zero set. -/
theorem local_ratio (hx : x ∈ a.U ⊓ b.U) :
    ∃ c : X → ℂ, ∀ᶠ y in 𝓝 x, A.Good c y ∧ a.w y = c y * b.w y := by
  apply b.divide x hx.2 _ (a.good x hx.1)
  filter_upwards [a.U.isOpen.eventually_mem hx.1] with y hy
  exact (a.zeros y hy).mp

theorem cancel (hi : interior Y = ∅) (hx : x ∈ b.U)
    {c d : X → ℂ} (hc : A.Good c x) (hd : A.Good d x)
    (he : ∀ᶠ y in 𝓝 x, c y * b.w y = d y * b.w y) : c x = d x := by
  by_contra hn
  have hu : x ∈ interior Y := by
    apply mem_interior_iff_mem_nhds.mpr
    have hh := (hc.continuousAt.sub hd.continuousAt).eventually_ne (sub_ne_zero.mpr hn)
    filter_upwards [hh,b.U.isOpen.eventually_mem hx,he] with y hy hu he'
    apply (b.zeros y hu).mpr
    exact (mul_eq_zero.mp (show (c y - d y) * b.w y = 0 by
      rw [sub_mul,he',sub_self])).resolve_left hy
  rw [hi] at hu
  exact hu

def ratio (x : X) : ℂ :=
  if hx : x ∈ a.U ⊓ b.U then (a.local_ratio b hx).choose x else 0

theorem ratio_eq (hx : x ∈ a.U ⊓ b.U) : a.w x = a.ratio b x * b.w x := by
  rw [ratio,dite_eq_left hx]
  exact (a.local_ratio b hx).choose_spec.self_of_nhds.2

theorem ratio_good (hi : interior Y = ∅) (hx : x ∈ a.U ⊓ b.U) : A.Good (a.ratio b) x := by
  obtain ⟨c,hc⟩ := a.local_ratio b hx
  apply hc.self_of_nhds.1.congr
  filter_upwards [(a.U ⊓ b.U).isOpen.eventually_mem hx,hc.eventually_nhds] with y hy hc'
  have hy' : y ∈ a.U ⊓ b.U := hy
  rw [ratio,dite_eq_left hy']
  have hd := (a.local_ratio b hy').choose_spec
  apply b.cancel hi hy'.2 hc'.self_of_nhds.1 hd.self_of_nhds.1
  filter_upwards [hc',hd] with z h₁ h₂
  exact h₁.2.symm.trans h₂.2

theorem ratio_inv (hi : interior Y = ∅) (hx : x ∈ a.U ⊓ b.U) :
    a.ratio b x * b.ratio a x = 1 := by
  apply a.cancel hi hx.1 (c := fun y => a.ratio b y * b.ratio a y)
    ((a.ratio_good b hi hx).mul (b.ratio_good a hi ⟨hx.2,hx.1⟩))
    (Atlas.good_const 1)
  filter_upwards [(a.U ⊓ b.U).isOpen.eventually_mem hx] with y hy
  rw [mul_assoc,← b.ratio_eq a ⟨hy.2,hy.1⟩,← a.ratio_eq b hy,one_mul]

end DefiningPatch

/-- The reduced divisor and its line bundle in v7, lines 848–860.
The overlap functions are units because the quotients in opposite
directions multiply to one. -/
theorem divisorEquations (h : A.Pure 3) (hy : hs.atlas.Pure 2) :
    Nonempty (Lecture.HolomorphicFrames A Y X) := by
  choose a ha using patch_exists h hy
  have hi := divisor_empty_interior h hy
  refine ⟨⟨fun x => (a x).U,fun x => ⟨x,ha x⟩,
    fun x => A.ofGood (a x).U (a x).w (a x).good,
    fun i j => ⟨A.ofGood _ ((a i).ratio (a j)) (fun _ hx => (a i).ratio_good (a j) hi hx),
      A.ofGood _ ((a j).ratio (a i)) (fun _ hx => (a j).ratio_good (a i) hi ⟨hx.2,hx.1⟩),
      ?_,?_⟩,
    fun i p => (a i).zeros _ p.property,hi,
    fun i j p => (a i).ratio_eq (a j) p.property⟩⟩
  · apply Subtype.ext
    funext p
    exact (a i).ratio_inv (a j) hi p.property
  · apply Subtype.ext
    funext p
    exact (a j).ratio_inv (a i) hi ⟨p.property.2,p.property.1⟩

end Projection

open Projection

variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {A : Atlas X} {Y : Set X} {P : X → ℂ} {S : TopologicalSpace.Opens ℂ}
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- Theorem 1.2 in the suspension of §3. The product description of
the divisor gives the sections used in the flow argument, and the open
tube fibers are equipped with the complex structures induced by π.
The smooth divisor supplies its own system of defining equations. -/
theorem theorem_1_2_of_product (h : A.Pure 3) (hs : IsSubmanifold A Y)
    (hp : ∀ x, A.Good P x) (hx : Submersive h P)
    (e : hs.atlas.Biholo (curveFamily S)) (hπ : ∀ y : Y, P y = ((e.e y).2 : ℂ))
    (M : TubeMap T Y) (U : Set X) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ P ⁻¹' {(z : ℂ)}) :
    ∃ W : ∀ z, Atlas (F z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular A (M.total z)) ∧
    (∀ z, Immersive (k z) h (M.total z)) ∧
    letI := h.charted
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    ∀ (finiteType flat : Circle → Prop)
      (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop),
    (∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z) →
    (∀ z, finiteType z → LocalLineTube (T.curve z)) →
    (∀ z, finiteType z → UedaExpressions (T.curve z)) →
    (∀ z, ¬ TorsionNormal z → ¬ finiteType z) →
    (∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ T.curve z ⊆ V ∧
      ∀ U, Candidate (T.radial z) StrongBoundary U → ¬ closure U ⊆ V) →
    (∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z) →
    (∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (T.radial z) (pshOn z)) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      ClassGamma finiteType flat z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)} := by
  choose W k hw using fun z => openFiber h hp hx
    (j := M.total z) (M.embedding.comp (T.embedding z)) ho (he z)
  refine ⟨W,k,fun z => (hw z).1,fun z => (hw z).2,?_⟩
  have hy := curve_pure e
  let := h.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let := h.complex ∞
  let := hy.charted
  let := hy.complex ∞
  let := Gluing.real_manifold (H 2) Y
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z) := fun z => (k z).complex ⊤
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H 3) X
  obtain ⟨B⟩ := fiberAtlas h k hp hx M U ho he (fun z => (hw z).1) (fun z => (hw z).2)
  have hne : Y.Nonempty := by
    let : T2Space K := M.embedding.t2Space
    let : ∀ z, T2Space (F z) := fun z => (T.embedding z).t2Space
    obtain ⟨u,hu⟩ := (T.square 1).geometry.2.nonempty
    exact ⟨M.total 1 u,(M.zero _).mpr hu⟩
  obtain ⟨C⟩ := divisorEquations h hy
  exact theorem_1_2_of_tangent_lifts C.cover (C.equations h) M B
    (simultaneous h hs hy hp hx ((product_sections e hπ).submersive hp) hne)

end DivisorNeighborhoods.Gamma
