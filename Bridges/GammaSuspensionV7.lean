module

public import Bridges.GammaFamilyV7
public import Bridges.SmoothReference

/-!
# The closed tubes over the parameter circle in v7, Section 3

Use local closed disks over the product of the square elliptic curve
and the parameter circle. The metric radius is the squared norm of the
canonical section on the threefold. The disk coordinate is used to
specify the outer boundary, independently of this metric.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent
open Kahler Exterior Coefficients Filter Set Bundle
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

abbrev Square := ℂ ⧸ squareLattice

private theorem square_compact : CompactSpace Square :=
  isCompact_univ_iff.mp (SquareCurve.geometry
    (Y := (univ : Set Square)) ⟨(Homeomorph.Set.univ _).symm⟩).1

abbrev ClosedDisk := ↥(Metric.closedBall (0 : ℂ) 1)

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K]

/-- Local tubular coordinates over the product in lines 827–867.
The fiber radius has been normalized to one in each disk. -/
structure FamilyTube (F : Circle → Type) [∀ z, TopologicalSpace (F z)]
    (K : Type) [TopologicalSpace K] where
  base : K → Square × Circle
  chart : ∀ _ : Square × Circle, Trivialization ClosedDisk base
  mem : ∀ p, p ∈ (chart p).baseSet
  length : K → ℝ
  coord : ∀ p x, x ∈ (chart p).source → ‖((chart p x).2 : ℂ)‖ = length x
  incl : ∀ z, F z → K
  embedding : ∀ z, Topology.IsEmbedding (incl z)
  interior : ∀ z, range (incl z) = {x | (base x).2 = z ∧ length x < 1}

namespace FamilyTube

variable (T : FamilyTube F K)

theorem continuous_base : Continuous T.base := by
  rw [continuous_iff_continuousAt]
  exact fun x => (T.chart (T.base x)).continuousAt_proj
    ((T.chart (T.base x)).mem_source.mpr (T.mem _))

theorem continuous_length : Continuous T.length := by
  rw [continuous_iff_continuousAt]
  intro x
  let c := T.chart (T.base x)
  have hx : x ∈ c.source := c.mem_source.mpr (T.mem _)
  apply (continuous_subtypeVal.continuousAt.comp
    (c.toOpenPartialHomeomorph.continuousAt hx).snd).norm.congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  exact (T.coord _ y hy).symm

include T in
/-- Finitely many compact pieces of the base, times a closed disk in
the corresponding local trivializations, cover all the closed tubes. -/
theorem compact : CompactSpace K := by
  let := square_compact
  choose L hc hi hl using fun p => exists_compact_subset (T.chart p).open_baseSet (T.mem p)
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover L
    (fun p _ => mem_interior_iff_mem_nhds.mp (hi p))
  have hk (p : Square × Circle) : IsCompact (T.base ⁻¹' L p) := by
    let c := T.chart p
    have hs : L p ×ˢ (univ : Set ClosedDisk) ⊆ c.target := fun _ h =>
      c.mem_target.mpr (hl p h.1)
    have he : T.base ⁻¹' L p = c.toOpenPartialHomeomorph.symm '' (L p ×ˢ univ) := by
      ext x
      constructor
      · intro hx
        have h : x ∈ c.source := c.mem_source.mpr (hl p hx)
        exact ⟨(T.base x,(c x).2),⟨hx,trivial⟩,by
          rw [c.mk_proj_snd h]; exact c.toOpenPartialHomeomorph.left_inv h⟩
      · rintro ⟨q,hq,rfl⟩
        rw [mem_preimage,c.proj_symm_apply (hs hq)]
        exact hq.1
    rw [he]
    exact ((hc p).prod isCompact_univ).image_of_continuousOn
      (c.toOpenPartialHomeomorph.continuousOn_symm.mono hs)
  refine ⟨?_⟩
  have he : (univ : Set K) = ⋃ p ∈ t, T.base ⁻¹' L p := by
    rw [← preimage_iUnion₂,show (⋃ p ∈ t, L p) = univ from eq_univ_of_univ_subset ht]
    rfl
  rw [he]
  exact t.finite_toSet.isCompact_biUnion (fun p _ => hk p)

theorem fiber (z : Circle) (x : F z) :
    (T.base (T.incl z x)).2 = z ∧ T.length (T.incl z x) < 1 := by
  have h : T.incl z x ∈ range (T.incl z) := mem_range_self _
  rwa [T.interior] at h

theorem outer : IsCompact {x | x ∉ range (T.incl (T.base x).2)} := by
  let := T.compact
  have he : {x | x ∉ range (T.incl (T.base x).2)} = {x | 1 ≤ T.length x} := by
    ext x
    simp [T.interior]
  rw [he]
  exact (isClosed_le continuous_const T.continuous_length).isCompact

/-- The curve in each open tube is the zero section. -/
def curve (z : Circle) := {x | T.length (T.incl z x) = 0}

private def disk (p : Square × Circle) (v : ClosedDisk) :=
  (T.chart p).toOpenPartialHomeomorph.symm (p,v)

private theorem disk_coord (p : Square × Circle) (v : ClosedDisk) :
    T.base (T.disk p v) = p ∧ T.length (T.disk p v) = ‖(v : ℂ)‖ := by
  let c := T.chart p
  have h : (p,v) ∈ c.target := c.mem_target.mpr (T.mem p)
  exact ⟨c.proj_symm_apply h,(T.coord _ _ (c.map_target h)).symm.trans
    (congrArg (fun q : (Square × Circle) × ClosedDisk => ‖(q.2 : ℂ)‖)
      (c.apply_symm_apply h))⟩

private def origin : ClosedDisk := ⟨0,by simp⟩

private theorem center_eq {x : K} (hx : T.length x = 0) {p q : Square × Circle}
    (hp : T.base x = p) (hq : p ∈ (T.chart q).baseSet) :
    x = (T.chart q).toOpenPartialHomeomorph.symm (p,origin) := by
  let c := T.chart q
  have h : x ∈ c.source := c.mem_source.mpr (hp.symm ▸ hq)
  have he : (c x).2 = origin := Subtype.ext (norm_eq_zero.mp ((T.coord q x h).trans hx))
  rw [← hp,← he,c.mk_proj_snd h]
  exact (c.toOpenPartialHomeomorph.left_inv h).symm

private theorem continuous_center : Continuous (fun p => T.disk p origin) := by
  rw [continuous_iff_continuousAt]
  intro p
  let c := T.chart p
  have h : (p,origin) ∈ c.target := c.mem_target.mpr (T.mem p)
  apply ((c.toOpenPartialHomeomorph.continuousAt_symm h).comp
    (f := fun q => (q,origin)) (continuousAt_id.prodMk_nhds continuousAt_const)).congr_of_eventuallyEq
  filter_upwards [c.open_baseSet.eventually_mem (T.mem p)] with q hq
  obtain ⟨hb,hl⟩ := T.disk_coord q origin
  exact T.center_eq (hl.trans norm_zero) hb hq

private theorem center_mem (z : Circle) (w : Square) :
    T.disk (w,z) origin ∈ range (T.incl z) := by
  obtain ⟨hb,hl⟩ := T.disk_coord (w,z) origin
  rw [T.interior]
  exact ⟨congrArg Prod.snd hb,(hl.trans norm_zero).trans_lt one_pos⟩

/-- The identification of the zero section in the fiber follows from
the product base and the charts, without a global frame of the normal line. -/
theorem square [∀ z, T2Space (F z)] (z : Circle) : SquareCurve (T.curve z) := by
  let := square_compact
  choose f hf using T.center_mem z
  have hm (w : Square) : f w ∈ T.curve z := by
    change T.length (T.incl z (f w)) = 0
    rw [hf]
    exact (T.disk_coord _ _).2.trans norm_zero
  have hg : Continuous f := by
    rw [(T.embedding z).continuous_iff]
    simp only [Function.comp_def,hf]
    exact T.continuous_center.comp (continuous_id.prodMk continuous_const)
  let g : Square → T.curve z := fun w => ⟨f w,hm w⟩
  have hb : Function.Bijective g := by
    constructor
    · intro u v huv
      have h : T.disk (u,z) origin = T.disk (v,z) origin :=
        (hf u).symm.trans ((congrArg (T.incl z) (congrArg Subtype.val huv)).trans (hf v))
      exact congrArg Prod.fst (((T.disk_coord (u,z) origin).1.symm.trans
        (congrArg T.base h)).trans (T.disk_coord (v,z) origin).1)
    · rintro ⟨x,hx⟩
      let w := (T.base (T.incl z x)).1
      have h : T.base (T.incl z x) = (w,z) := Prod.ext rfl (T.fiber z x).1
      exact ⟨w,Subtype.ext ((T.embedding z).injective ((hf w).trans
        (T.center_eq hx h (T.mem _)).symm))⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) (hg.subtype_mk hm)⟩

private abbrev Disk := ↥(Metric.ball (0 : ℂ) 1)

private def closeDisk (x : Disk) : ClosedDisk := ⟨x.val,Metric.ball_subset_closedBall x.property⟩

private theorem disk_mem (z : Circle) (w : Square) (v : Disk) :
    T.disk (w,z) (closeDisk v) ∈ range (T.incl z) := by
  obtain ⟨hb,hl⟩ := T.disk_coord (w,z) (closeDisk v)
  rw [T.interior]
  refine ⟨congrArg Prod.snd hb,hl.trans_lt ?_⟩
  change ‖(v : ℂ)‖ < 1
  simpa only [Metric.mem_ball,dist_zero_right] using v.property

include T in
/-- Derive the topology of the restricted surface directly in the
family. Every open disk fiber meets the connected zero section. -/
theorem surface [∀ z, T2Space (F z)] (z : Circle) :
    ConnectedSpace (F z) ∧ NoncompactSpace (F z) := by
  let := isConnected_iff_connectedSpace.mp
    (Metric.isConnected_ball (x := (0 : ℂ)) (show (0 : ℝ) < 1 from one_pos))
  choose f hf using T.disk_mem z
  have hc (w : Square) : Continuous (f w) := by
    rw [(T.embedding z).continuous_iff]
    simp only [Function.comp_def,hf]
    let c := T.chart (w,z)
    have h : Continuous closeDisk := continuous_subtypeVal.subtype_mk _
    exact c.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_const.prodMk h) (fun _ => c.mem_target.mpr (T.mem _))
  have hl (w : Square) (v : Disk) :
      T.length (T.incl z (f w v)) = ‖(v : ℂ)‖ := by
    rw [hf]
    exact (T.disk_coord _ _).2
  constructor
  · have hy := (T.square z).geometry.2
    obtain ⟨a,ha⟩ := hy.nonempty
    let U := fun w => T.curve z ∪ range (f w)
    have hu : (⋃ w, U w) = univ := by
      apply eq_univ_of_forall
      intro x
      let k := T.incl z x
      let w := (T.base k).1
      have hb : T.base k = (w,z) := Prod.ext rfl (T.fiber z x).1
      let c := T.chart (w,z)
      have h : k ∈ c.source := c.mem_source.mpr (hb.symm ▸ T.mem _)
      have hv : ((c k).2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball,dist_zero_right,T.coord _ k h]
        exact (T.fiber z x).2
      let v : Disk := ⟨_,hv⟩
      refine mem_iUnion.mpr ⟨w,Or.inr ⟨v,(T.embedding z).injective ((hf _ _).trans ?_)⟩⟩
      change c.toOpenPartialHomeomorph.symm ((w,z),(c k).2) = k
      have he : ((w,z),(c k).2) = c k := by
        exact (congrArg (fun p => (p,(c k).2)) hb.symm).trans (c.mk_proj_snd h)
      rw [he]
      exact c.toOpenPartialHomeomorph.left_inv h
    refine connectedSpace_iff_univ.mpr ⟨⟨a,trivial⟩,?_⟩
    rw [← hu]
    apply isPreconnected_iUnion ⟨a,mem_iInter.mpr (fun _ => Or.inl ha)⟩
    intro w
    let v : Disk := ⟨0,Metric.mem_ball_self one_pos⟩
    exact IsPreconnected.union (f w v) ((hl w v).trans norm_zero)
      (mem_range_self v) hy.isPreconnected (isConnected_range (hc w)).isPreconnected
  · constructor
    intro hk
    have h := hk.image (T.continuous_length.comp (T.embedding z).continuous)
    have he : (T.length ∘ T.incl z) '' univ = Ico 0 1 := by
      ext r
      constructor
      · rintro ⟨x,_,rfl⟩
        let k := T.incl z x
        have hx : k ∈ (T.chart (T.base k)).source :=
          (T.chart _).mem_source.mpr (T.mem _)
        exact ⟨(norm_nonneg _).trans_eq (T.coord _ k hx),(T.fiber z x).2⟩
      · intro hr
        let v : Disk := ⟨r,by simpa [Metric.mem_ball,Real.norm_eq_abs,abs_of_nonneg hr.1]
          using hr.2⟩
        exact ⟨f 0 v,trivial,(hl 0 v).trans (by
          change ‖(r : ℂ)‖ = r
          simp [Real.norm_eq_abs,abs_of_nonneg hr.1])⟩
    rw [he] at h
    exact one_pos.not_ge (isClosed_Ico_iff.mp h.isClosed)

end FamilyTube

/-- Embedding of the closed tubes in the threefold before restriction.
The smooth divisor meets each closed disk at its origin. -/
structure TubeMap {A : Type} [TopologicalSpace A] (T : FamilyTube F K) (Y : Set A) where
  j : K → A
  embedding : Topology.IsEmbedding j
  zero : ∀ x, j x ∈ Y ↔ T.length x = 0

variable {T : FamilyTube F K}
    {A : Type} [TopologicalSpace A] {Y : Set A}

section Metric
variable [ChartedSpace (H 3) A]
    {I : Type} {U : I → Set A} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H 3) U}
    (cover : ∀ a : A, ∃ i, a ∈ U i) (D : Equations Y L) (g : Reference L)

/-- The squared norm of the canonical section in (3.1) is smooth on
the threefold, including on the divisor. -/
theorem smooth_section_sq :
    ContMDiff 𝓘(ℝ,H 3) 𝓘(ℝ) ∞ (fun a => g.radius cover D a ^ 2) := by
  intro x
  obtain ⟨i,hi⟩ := cover x
  have h := (L.isOpen i).mem_nhds hi
  have hw := Patching.real_smooth ((D.hol i).contMDiffAt h)
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) (D.w i x) := contDiffAt_id.norm_sq ℂ
  apply (((g.smooth i).contMDiffAt h).mul (hn.contMDiffAt.comp x hw)).congr_of_eventuallyEq
  filter_upwards [h] with y hy
  exact g.radius_sq cover D hy

namespace TubeMap
variable (M : TubeMap T Y)

theorem section_zero (x : K) : g.radius cover D (M.j x) ^ 2 = 0 ↔ T.length x = 0 := by
  obtain ⟨i,hi⟩ := cover (M.j x)
  rw [g.radius_sq cover D hi,← M.zero, D.support i _ hi]
  simp [(g.pos i _ hi).ne']

/-- Restrict a smooth Hermitian metric to the closed tubes.
Compactness of the fibers and the union of their outer boundaries,
and nonvanishing there, are all consequences of the construction. -/
def closed (M : TubeMap T Y) (g : Reference L) : ClosedTubes F K where
  proj x := (T.base x).2
  compact z := by
    let := T.compact
    exact (isClosed_singleton.preimage T.continuous_base.snd).isCompact
  incl := T.incl
  embedding := T.embedding
  proj_incl := fun z x => (T.fiber z x).1
  outer := T.outer
  normSq x := g.radius cover D (M.j x) ^ 2
  frame x := by
    obtain ⟨i,hi⟩ := cover (M.j x)
    have hu := (L.isOpen i).mem_nhds hi
    have hc := M.embedding.continuous.continuousAt (x := x)
    have hs := ((g.smooth i).contMDiffAt hu).continuousAt
    refine ⟨D.w i ∘ M.j,fun u => -Real.log (g.r i (M.j u)),
      ((D.hol i).contMDiffAt hu).continuousAt.comp hc,
      ((hs.log (g.pos i _ hi).ne').comp hc).neg,?_⟩
    filter_upwards [hc.eventually hu] with y hy
    rw [g.radius_sq cover D hy,neg_neg,Real.exp_log (g.pos i _ hy),mul_comm]
    rfl
  disjoint x hx := by
    intro he
    apply hx
    rw [T.interior]
    exact ⟨rfl,((M.section_zero cover D g x).mp he).trans_lt one_pos⟩

theorem curve (z : Circle) : (M.closed cover D g).curve z = T.curve z :=
  Set.ext (fun x => M.section_zero cover D g (T.incl z x))

/-- Choose the smooth metric on the divisor bundle on the total space.
The rescaling in (3.1) uses one constant for the whole circle. -/
theorem metric [IsManifold 𝓘(ℂ,H 3) ∞ A] [T2Space A] [SigmaCompactSpace A] :
    ∃ (g : Reference L) (c : ℝ), 0 < c ∧
      ContMDiff 𝓘(ℝ,H 3) 𝓘(ℝ) ∞ (fun a => c * g.radius cover D a ^ 2) ∧
      (∀ x, T.length x = 1 → 1 < c * g.radius cover D (M.j x) ^ 2) ∧
      ∀ z x, (M.closed cover D g).radius z x = c * g.radius cover D (M.j (T.incl z x)) ^ 2 := by
  obtain ⟨h⟩ := L.exists_reference cover
  let C := M.closed cover D h
  refine ⟨h,C.rescale.choose,C.rescale.choose_spec.1,
    contMDiff_const.mul (smooth_section_sq cover D h),?_,fun _ _ => rfl⟩
  intro x hx
  apply C.rescale.choose_spec.2
  change x ∉ range (T.incl (T.base x).2)
  rw [T.interior]
  exact fun h' => hx.not_lt h'.2

end TubeMap

end Metric

/-- A partial identification preserving the equation of the curve
locally sends the whole compact curve onto the connected target curve. -/
private theorem curve_image {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] {C : Set X} {C' : Set Z} (hc : IsCompact C) (hn : C.Nonempty)
    (hc' : IsConnected C') (e : OpenPartialHomeomorph X Z)
    (h : ∀ x ∈ C, ∀ᶠ u in 𝓝 x, u ∈ e.source ∧ (u ∈ C ↔ e u ∈ C')) :
    e '' C = C' := by
  let := isConnected_iff_connectedSpace.mp hc'
  have hs : C ⊆ e.source := fun _ hx => (h _ hx).self_of_nhds.1
  have ht : MapsTo e C C' := fun _ hx => (h _ hx).self_of_nhds.2.mp hx
  let W := (Subtype.val : C' → Z) ⁻¹' (e '' C)
  have hw : IsClosed W := (hc.image_of_continuousOn
    (e.continuousOn.mono hs)).isClosed.preimage continuous_subtypeVal
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    obtain ⟨x,hx,he⟩ := hv
    have hv' : v.val ∈ e.target := he ▸ e.map_source (hs hx)
    have hi : Tendsto (e.symm ∘ (Subtype.val : C' → Z)) (𝓝 v) (𝓝 x) := by
      have h' := ((e.continuousAt_symm hv').comp
        (f := (Subtype.val : C' → Z)) continuousAt_subtypeVal).tendsto
      rwa [Function.comp_apply,← he,e.left_inv (hs hx)] at h'
    filter_upwards [hi.eventually (h _ hx),continuousAt_subtypeVal.eventually
      (e.open_target.eventually_mem hv')] with w h' hw'
    exact ⟨e.symm w.val,h'.2.mpr ((e.right_inv hw').symm ▸ w.property),e.right_inv hw'⟩
  obtain ⟨x,hx⟩ := hn
  have he : W = univ := IsClopen.eq_univ ⟨hw,ho⟩ ⟨⟨_,ht hx⟩,x,hx,rfl⟩
  refine Subset.antisymm ht.image_subset ?_
  intro y hy
  exact show (⟨y,hy⟩ : C') ∈ W by rw [he]; trivial

variable [∀ z, ChartedSpace (H 2) (F z)]

/-- Local smooth identifications in the threefold, as in lines 929–937.
Preservation of the divisor is required only as a germ at each point
of the reference curve. -/
def TubeMap.LocalMotion (M : TubeMap T Y) : Prop :=
  ∀ z U, IsOpen U → T.curve z ⊆ U → IsCompact (closure U) →
    ∃ e : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y),
      e z = OpenPartialHomeomorph.refl (F z) ∧ MovingCoordinates e U ∧
      (∀ x ∈ closure U, ContinuousAt (fun p : Circle × F z =>
        M.j (T.incl p.1 (e p.1 p.2))) (z,x)) ∧
      ∀ x ∈ T.curve z, ∀ᶠ p : Circle × F z in 𝓝 (z,x),
        p.2 ∈ T.curve z ↔ e p.1 p.2 ∈ T.curve p.1

variable [∀ z, T2Space (F z)]

theorem TubeMap.LocalMotion.transport {M : TubeMap T Y} (h : M.LocalMotion)
    (C : ClosedTubes F K) (hC : ∀ z, C.curve z = T.curve z)
    (hi : C.incl = T.incl) : JointTransport C := by
  intro z U hU
  have hs : T.curve z ⊆ U := by rw [← hC,← C.zero_set]; exact hU.contains
  obtain ⟨e,hid,hm,hc,he⟩ := h z U hU.isOpen hs hU.compact
  refine ⟨e,hid,hm,?_,?_⟩
  · intro x hx
    rw [hi]
    exact M.embedding.isInducing.continuousAt_iff.mpr (hc x hx)
  have hy := (T.square z).geometry
  have hn : ∀ᶠ y in 𝓝 z, ∀ x ∈ T.curve z, ∀ᶠ u in 𝓝 x,
      u ∈ (e y).source ∧ (u ∈ T.curve z ↔ e y u ∈ T.curve y) := by
    apply hy.1.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨_,_,_,_,_,ht⟩ := hm x (subset_closure (hs hx))
    have hg := (ht.mono (fun _ hp => hp.1)).and (he x hx)
    filter_upwards [hg.eventually_nhds] with p hp
    have hf : ContinuousAt (fun u => (p.1,u)) p.2 := continuousAt_const.prodMk_nhds continuousAt_id
    exact hf.eventually hp
  filter_upwards [hn] with y hy'
  rw [hC,hC]
  exact curve_image hy.1 hy.2.nonempty (T.square y).geometry.2 (e y) hy'

section Motion
omit [∀ z, T2Space (F z)]

variable [ChartedSpace (H 3) A] (M : TubeMap T Y)

namespace TubeMap

def total (z : Circle) (x : F z) : A := M.j (T.incl z x)

/-- Holomorphic submersion charts over the annulus. Restricting a chart
to a single fiber gives one of that fiber's holomorphic coordinates. -/
def SubmersionCharts : Prop :=
  ∀ z (x : F z), ∃ c : OpenPartialHomeomorph A (ℂ × H 2),
    M.total z x ∈ c.source ∧ ContMDiffOn 𝓘(ℝ,ℂ × H 2) 𝓘(ℝ,H 3) ∞ c.symm c.target ∧
    ∀ y (u : F y), M.total y u ∈ c.source →
      ∃ d : OpenPartialHomeomorph (F y) (H 2),
        d ∈ IsManifold.maximalAtlas 𝓘(ℂ,H 2) ⊤ (F y) ∧ u ∈ d.source ∧
        ∀ᶠ v in 𝓝 u, c (M.total y v) = ((y : ℂ),d v)

/-- Output of the parameter-direction flow argument of v7. The local
inverse transport is a smooth function on the threefold, with values
in the reference fiber. The forward motion is used only continuously. -/
def LocalIdentifications : Prop :=
  ∀ z U, IsOpen U → T.curve z ⊆ U → IsCompact (closure U) →
    ∃ e : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y),
      e z = OpenPartialHomeomorph.refl (F z) ∧
      (∀ x ∈ closure U, ContinuousAt (fun p : Circle × F z =>
        M.total p.1 (e p.1 p.2)) (z,x) ∧ ∃ R : A → F z,
          (∀ᶠ a in 𝓝 (M.total z x), ContMDiffAt 𝓘(ℝ,H 3) 𝓘(ℝ,H 2) ∞ R a) ∧
          ∀ᶠ p : Circle × F z in 𝓝 (z,x), p.2 ∈ (e p.1).source ∧
            ∀ᶠ v in 𝓝 (e p.1 p.2), (e p.1).symm v = R (M.total p.1 v)) ∧
      ∀ x ∈ T.curve z, ∀ᶠ p : Circle × F z in 𝓝 (z,x),
        M.total z p.2 ∈ Y ↔ M.total p.1 (e p.1 p.2) ∈ Y

variable [∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z)]

private theorem transition {y : Circle} {u : F y} {d : OpenPartialHomeomorph (F y) (H 2)}
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ,H 2) ⊤ (F y)) (hu : u ∈ d.source) :
    let c := chartAt (H 2) u
    AnalyticAt ℂ (d ∘ c.symm) (c u) ∧ AnalyticAt ℂ (c ∘ d.symm) (d u) ∧
      ∀ᶠ w in 𝓝 (c u), c (d.symm (d (c.symm w))) = w := by
  let c := chartAt (H 2) u
  have hs : u ∈ c.source := mem_chart_source _ _
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ,H 2) ⊤ (F y) :=
    IsManifold.chart_mem_maximalAtlas u
  refine ⟨ContDiffAt.analyticAt (ContMDiffAt.contDiffAt
    ((contMDiffAt_of_mem_maximalAtlas hd hu).comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hs)) (c.left_inv hs))),
    ContDiffAt.analyticAt (ContMDiffAt.contDiffAt
      ((contMDiffAt_of_mem_maximalAtlas hc hs).comp_of_eq
        (contMDiffAt_symm_of_mem_maximalAtlas hd (d.map_source hu)) (d.left_inv hu))),?_⟩
  have ht : Tendsto c.symm (𝓝 (c u)) (𝓝 u) := by
    simpa only [c.left_inv hs] using (c.continuousAt_symm (c.map_source hs)).tendsto
  filter_upwards [ht.eventually (d.open_source.eventually_mem hu),
    c.open_target.eventually_mem (c.map_source hs)] with w hw hw'
  exact (congrArg c (d.left_inv hw)).trans (c.right_inv hw')

/-- Compute the moving coordinates of Lemma 3.1 from the submersion
and the local smooth identifications. The chart on each fiber can be
chosen separately. -/
theorem localMotion (hc : M.SubmersionCharts) (h : M.LocalIdentifications) :
    M.LocalMotion := by
  intro z U ho hu hk
  obtain ⟨e,hid,hm,hy⟩ := h z U ho hu hk
  refine ⟨e,hid,?_,fun x hx => (hm x hx).1,?_⟩
  · intro x hx
    obtain ⟨ha,R,hR,hg⟩ := hm x hx
    obtain ⟨c,hs,hi,hd⟩ := hc z x
    let a := fun p : Circle × F z => M.total p.1 (e p.1 p.2)
    let q := c ∘ a
    have ha' : a (z,x) = M.total z x := by simp [a,hid]
    have hs' : a (z,x) ∈ c.source := ha'.symm ▸ hs
    have ht := c.map_source hs'
    refine ⟨q,R ∘ c.symm,(c.continuousAt hs').comp ha,?_,?_,?_⟩
    · have he : (e z).symm (e z x) = R (a (z,x)) := hg.self_of_nhds.2.self_of_nhds
      dsimp only [q,Function.comp_apply]
      rw [c.left_inv hs',← he]
      exact (e z).left_inv hg.self_of_nhds.1
    · have ht' : Tendsto c.symm (𝓝 (q (z,x))) (𝓝 (M.total z x)) := by
        simpa only [q,Function.comp_apply,ha',c.left_inv hs] using
          (c.continuousAt_symm ht).tendsto
      filter_upwards [ht'.eventually hR,c.open_target.eventually_mem ht] with w hw hw'
      exact hw.comp w (hi.contMDiffAt (c.open_target.mem_nhds hw'))
    · filter_upwards [hg,ha.eventually (c.open_source.eventually_mem hs')] with p hp hp'
      let u := e p.1 p.2
      let b := chartAt (H 2) u
      obtain ⟨d,h₁,h₂,h₃⟩ := hd p.1 u hp'
      obtain ⟨hf,hf',he⟩ := transition h₁ h₂
      have hu' : u ∈ b.source := mem_chart_source _ _
      have hb : Tendsto b.symm (𝓝 (b u)) (𝓝 u) := by
        simpa only [b.left_inv hu'] using (b.continuousAt_symm (b.map_source hu')).tendsto
      refine ⟨hp.1,d ∘ b.symm,?_,hf,⟨b ∘ d.symm,?_,he⟩,?_⟩
      · change c (M.total p.1 u) = ((p.1 : ℂ),d (b.symm (b u)))
        rw [b.left_inv hu']
        exact h₃.self_of_nhds
      · change AnalyticAt ℂ _ (d (b.symm (b u)))
        rw [b.left_inv hu']
        exact hf'
      · have hct : Continuous (M.total p.1) :=
          M.embedding.continuous.comp (T.embedding p.1).continuous
        filter_upwards [hb.eventually hp.2,hb.eventually h₃,
          hb.eventually (hct.continuousAt.eventually (c.open_source.eventually_mem hp'))]
          with w hw hw' hw''
        change (e p.1).symm (b.symm w) = R (c.symm ((p.1 : ℂ),d (b.symm w)))
        rw [hw,← hw',c.left_inv hw'']
  · intro x hx
    filter_upwards [hy x hx] with p hp
    exact ((M.zero _).symm.trans hp).trans (M.zero _)

end TubeMap
end Motion

section Potential

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X] {C : Set X}

local notation "B" => (Fin 3 → ℝ)

/-- In the finite-type case the ordinary smooth tubular chart is only
needed near the zero section, not up to the boundary of the open fiber. -/
def LocalLineTube (C : Set X) : Prop :=
  ∃ (E : C → Type) (_ : ∀ b, NormedAddCommGroup (E b)) (_ : ∀ b, NormedSpace ℝ (E b))
    (_ : TopologicalSpace (TotalSpace ℂ E))
    (_ : ChartedSpace B (UnitNormals E)), Nonempty (LineTube E)

theorem UedaPotential.localTube [T2Space X] {ρ : X → ℝ} (h : UedaPotential C)
    (he : SquareCurve C) (ht : LocalLineTube C) (hz : {x | ρ x = 0} = C) :
    SmoothTubularPotential ρ := by
  obtain ⟨E,n,r,t,c,⟨P⟩⟩ := ht
  obtain ⟨Φ,ℓ,D,hℓ,hp⟩ := h
  exact P.potential he.geometry.1 he.geometry.2 hz D hℓ hp

/-- Conditions in a chart of Ueda's potential, before restricting
the chart to the open set on which the smooth factor is positive. -/
structure UedaExpressionAt (C : Set X) (Φ : X → ℝ) (ℓ : ℕ)
    (c : OpenPartialHomeomorph X (ℂ × ℂ)) (b : X → ℝ) (y : X) : Prop where
  mem : y ∈ c.source
  hol : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) ∞ c y
  inv : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,H 2) ∞ c.symm (c y)
  defines : (c y).2 = 0 ↔ y ∈ C
  smooth : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ b y
  one : y ∈ C → b y = 1
  off : y ∉ C → Φ y = (‖(c y).2‖ ^ (2 * ℓ))⁻¹ * b y ∧
    ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ y) v

/-- Ueda's local expression at each point of the curve (lines
912–919), in a holomorphic coordinate transverse to the curve.
Only the normalization on the curve is needed for the smooth factor. -/
def UedaExpressions (C : Set X) : Prop :=
  ∃ (Φ : X → ℝ) (ℓ : ℕ), 0 < ℓ ∧ ∀ x ∈ C,
    ∃ (c : OpenPartialHomeomorph X (ℂ × ℂ)) (b : X → ℝ),
      ∀ᶠ y in 𝓝 x, UedaExpressionAt C Φ ℓ c b y

/-- Shrink the charts to ensure the smooth factors stay positive
and select the finite cover used in the proof of Lemma 3.1. -/
theorem UedaExpressions.finite (h : UedaExpressions C) (hk : IsCompact C) :
    UedaPotential C := by
  classical
  obtain ⟨Φ,ℓ,hℓ,he⟩ := h
  choose c b hc using fun x : C => he x x.property
  have hb (x : C) : ∀ᶠ y in 𝓝 x.val, 0 < b x y := by
    have hu := (hc x).self_of_nhds
    exact hu.smooth.continuousAt.eventually (lt_mem_nhds ((hu.one x.property).symm ▸ one_pos))
  choose V hV ho hx using fun x : C => mem_nhds_iff.mp ((hc x).and (hb x))
  have hv : C ⊆ ⋃ x : C, V x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover V ho hv
  let e := Fintype.equivFin s
  let p := fun j => (e.symm j).val
  have hd : C ⊆ ⋃ j, V (p j) := by
    intro x h
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (hs h)
    exact mem_iUnion.mpr ⟨e ⟨a,ha⟩,by simpa [p] using hx'⟩
  let D : UedaCover C Φ ℓ := {
    count := Fintype.card s
    V := fun j => V (p j)
    open_set := fun j => ho (p j)
    covers := hd
    w := fun j x => (c (p j) x).2
    b := fun j => b (p j)
    holomorphic := fun j x h => contDiffAt_snd.contMDiffAt.comp x (hV (p j) h).1.hol
    regular := fun j x h _ =>
      ⟨c (p j),(hV (p j) h).1.mem,(hV (p j) h).1.hol,(hV (p j) h).1.inv,EventuallyEq.rfl⟩
    defines := fun j _ h => (hV (p j) h).1.defines
    smooth := fun j _ h => (hV (p j) h).1.smooth
    positive := fun j _ h => (hV (p j) h).2
    one := fun j _ h => (hV (p j) h).1.one
    formula := fun j _ h h' => ((hV (p j) h).1.off h').1 }
  refine ⟨Φ,ℓ,D,hℓ,?_⟩
  intro x h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h.1
  exact ((hV (p j) hj).1.off h.2).2

end Potential

/-- In the final statement only the zero set matters, so use the
disk coordinate instead of retaining the arbitrary metric. -/
def FamilyTube.radial (T : FamilyTube F K) (z : Circle) (x : F z) :=
  T.length (T.incl z x)

private theorem candidate_iff {X : Type} [TopologicalSpace X] {ρ σ : X → ℝ}
    {strong : Set X → Prop} {U : Set X} (h : {x | ρ x = 0} = {x | σ x = 0}) :
    Candidate ρ strong U ↔ Candidate σ strong U := by
  constructor
  · intro u
    exact ⟨u.isOpen,u.connected,by rw [← h]; exact u.contains,
      u.compact,u.boundaryConnected,u.boundaryCondition⟩
  · intro u
    exact ⟨u.isOpen,u.connected,by rw [h]; exact u.contains,
      u.compact,u.boundaryConnected,u.boundaryCondition⟩

omit [∀ z, T2Space (F z)] in
/-- Theorem 1.2 from the disk charts over the parameter circle, the
divisor of the threefold and the local identifications of Lemma 3.1.
The auxiliary metric for defining the open dense sets is constructed
inside the proof. The local normal chart and the Ueda potential are
invoked only in the finite-type case. -/
theorem theorem_1_2_of_family_tube
    [ChartedSpace (H 3) A] [IsManifold 𝓘(ℂ,H 3) ∞ A] [T2Space A] [SigmaCompactSpace A]
    [∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z)]
    {I : Type} {U : I → Set A} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H 3) U}
    (cover : ∀ a : A, ∃ i, a ∈ U i) (D : Equations Y L)
    (M : TubeMap T Y) (hc : M.SubmersionCharts) (hm : M.LocalIdentifications)
    (finiteType flat : Circle → Prop)
    (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hTube : ∀ z, finiteType z → LocalLineTube (T.curve z))
    (hUeda : ∀ z, finiteType z → UedaExpressions (T.curve z))
    (hInfinite : ∀ z, ¬ TorsionNormal z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ T.curve z ⊆ V ∧
      ∀ U, Candidate (T.radial z) StrongBoundary U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (T.radial z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      ClassGamma finiteType flat z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)} := by
  let _ : ∀ z, T2Space (F z) := fun z =>
    (M.embedding.comp (T.embedding z)).t2Space
  obtain ⟨g⟩ := L.exists_reference cover
  let C := M.closed cover D g
  have hz (z : Circle) : {x | C.radius z x = 0} = {x | T.radial z x = 0} :=
    (C.zero_set z).trans (M.curve cover D g z)
  have ht := (M.localMotion hc hm).transport C (M.curve cover D g) rfl
  have hβ (z : Circle) (hf : flat z) :
      ∃ V : Set (F z), IsOpen V ∧ {x | C.radius z x = 0} ⊆ V ∧
        ∀ U, Candidate (C.radius z) StrongBoundary U → ¬ closure U ⊆ V := by
    obtain ⟨V,hV,hv,h⟩ := hFlat z hf
    exact ⟨V,hV,by rw [hz]; exact hv,fun U hu => h U ((candidate_iff (hz z)).mp hu)⟩
  have hps (z : Circle) : BoundedPSH (C.radius z) (pshOn z) ↔
      BoundedPSH (T.radial z) (pshOn z) := by
    unfold BoundedPSH
    rw [hz]
  have hd := theorem_1_2_of_joint_transport C finiteType flat pshOn ht hFinite
    (fun z h => ((hUeda z h).finite (T.square z).geometry.1).localTube
      (T.square z) (hTube z h) (hz z))
    (fun z h => hInfinite z (mt (torsionNormal_iff z).mp h)) hβ hKOiii
    (fun z h h' => (hps z).mpr (hKO z h h'))
  apply hd.mono
  intro z h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hco,hn⟩ := T.surface z
  refine ⟨h₁,mt (torsionNormal_iff z).mp h₁,T.square z,hco,hn,h₂,?_,(hps z).mp h₄⟩
  intro V ho hv
  obtain ⟨W,hw,hi⟩ := h₃ V ho (by rw [hz]; exact hv)
  exact ⟨W,(candidate_iff (hz z)).mp hw,hi⟩

end DivisorNeighborhoods.Gamma
