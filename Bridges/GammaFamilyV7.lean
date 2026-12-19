module

public import Bridges.GammaMotionV7

/-!
# Normal bundles in the suspension family of v7, Theorem 1.2

The chosen fibers are open tubes about the square elliptic curve.
Local unitary frames give the geometry of their circle bundles. An
ordinary tubular chart can be restricted to the open cover in Ueda's
potential construction independently of the original tube radius.

The suspension and its fiber identifications are inputs. For the flat
multipliers given in the paper, the torsion criterion is expressed by
trivializations on the universal cover.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent
open Kahler Exterior Coefficients Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open Bundle
local notation "B" => (Fin 3 → ℝ)

variable {X : Type} [TopologicalSpace X] {Y : Set X}

/-- The unit vectors in the normal line over the elliptic curve. -/
abbrev UnitNormals (E : Y → Type) [∀ b, NormedAddCommGroup (E b)] :=
  {n : TotalSpace ℂ E // ‖n.2‖ = 1}

/-- Unitary local frames of the normal bundle. We use only the
norm and multiplication by real scalars in these frames. -/
structure NormalFrames (E : Y → Type) [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (TotalSpace ℂ E)] where
  chart : ∀ _ : Y, Trivialization ℂ (TotalSpace.proj (F := ℂ) (E := E))
  at_base : ∀ b, b ∈ (chart b).baseSet
  length : ∀ b n, n ∈ (chart b).source → ‖(chart b n).2‖ = ‖n.2‖
  scale : ∀ b (n : TotalSpace ℂ E) (r : ℝ), n ∈ (chart b).source →
    (chart b ⟨n.1,r • n.2⟩).2 = r • (chart b n).2

variable {E : Y → Type} [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (TotalSpace ℂ E)]

/-- Projection of the unit normal circle bundle. -/
def foot (u : UnitNormals E) : Y := u.val.1

/-- The vector of signed length `t` on a normal ray. -/
def ray (t : ℝ) (u : UnitNormals E) : TotalSpace ℂ E := ⟨foot u,t • u.val.2⟩

namespace NormalFrames
variable (e : NormalFrames E)
include e

theorem continuous_foot : Continuous (foot (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact ((e.chart (foot u)).continuousAt_proj
    ((e.chart (foot u)).mem_source.mpr (e.at_base (foot u)))).comp
      (f := Subtype.val) continuousAt_subtypeVal

theorem continuous_length : Continuous (fun n : TotalSpace ℂ E => ‖n.2‖) := by
  rw [continuous_iff_continuousAt]
  intro n
  let c := e.chart n.1
  have hn : n ∈ c.source := c.mem_source.mpr (e.at_base n.1)
  apply (c.toOpenPartialHomeomorph.continuousAt hn).snd.norm.congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hn] with m hm
  exact (e.length _ _ hm).symm

/-- The unit circle bundle is locally a product. -/
def unitChart (b : Y) {s : Set Y} (hs : s ⊆ (e.chart b).baseSet) :
    (foot (E := E) ⁻¹' s) ≃ₜ s × Circle := by
  let c := e.chart b
  have hm (u : (foot (E := E) ⁻¹' s)) : u.val.val ∈ c.source :=
    c.mem_source.mpr (hs u.property)
  have ht (p : s × Circle) : (p.1.val,(p.2 : ℂ)) ∈ c.target := c.mem_target.mpr (hs p.1.property)
  let f : (foot (E := E) ⁻¹' s) → s × Circle := fun u =>
    (⟨foot u.val,u.property⟩,
      ⟨(c u.val.val).2,by
        change (c u.val.val).2 ∈ Metric.sphere (0 : ℂ) 1
        rw [Metric.mem_sphere,dist_zero_right]
        refine (e.length b _ (hm u)).trans ?_
        exact u.val.property⟩)
  let g := fun p : s × Circle =>
    (⟨⟨c.toOpenPartialHomeomorph.symm (p.1.val,(p.2 : ℂ)),by
        refine (e.length b _ (c.map_target (ht p))).symm.trans ?_
        exact (congrArg (fun q : Y × ℂ => ‖q.2‖)
          (c.toOpenPartialHomeomorph.right_inv (ht p))).trans (Circle.norm_coe p.2)⟩,by
      change (c.toOpenPartialHomeomorph.symm (p.1.val,(p.2 : ℂ))).1 ∈ s
      rw [c.proj_symm_apply (ht p)]
      exact p.1.property⟩ : (foot (E := E) ⁻¹' s))
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    change c.toOpenPartialHomeomorph.symm (u.val.val.1,(c u.val.val).2) = u.val.val
    rw [c.mk_proj_snd (hm u)]
    exact c.toOpenPartialHomeomorph.left_inv (hm u)
  · intro p
    apply Prod.ext
    · exact Subtype.ext (c.proj_symm_apply (ht p))
    · exact Subtype.ext (congrArg Prod.snd (c.toOpenPartialHomeomorph.right_inv (ht p)))
  · have hc : Continuous (fun u : (foot (E := E) ⁻¹' s) => c u.val.val) :=
      c.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal) hm
    exact ((e.continuous_foot.comp continuous_subtypeVal).subtype_mk _).prodMk
      (hc.snd.subtype_mk _)
  · have hc : Continuous (fun p : s × Circle =>
        c.toOpenPartialHomeomorph.symm (p.1.val,(p.2 : ℂ))) :=
      c.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop) ht
    exact (hc.subtype_mk _).subtype_mk _

theorem open_foot : IsOpenMap (foot (E := E)) := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u,hu,rfl⟩
  let b := foot u
  let s := (e.chart b).baseSet
  let d := e.unitChart b (s := s) subset_rfl
  let W := Subtype.val '' (Prod.fst '' (d '' (Subtype.val ⁻¹' V)))
  have ho : IsOpen W := (e.chart b).open_baseSet.isOpenMap_subtypeVal _
    (isOpenMap_fst _ (d.isOpenMap _ (hV.preimage continuous_subtypeVal)))
  have hx : foot u ∈ W := by
    let v : (foot (E := E) ⁻¹' s) := ⟨u,e.at_base b⟩
    exact ⟨(d v).1,⟨d v,⟨v,hu,rfl⟩,rfl⟩,rfl⟩
  refine mem_of_superset (ho.mem_nhds hx) ?_
  rintro _ ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
  exact ⟨v.val,hv,rfl⟩

def fiber (e : NormalFrames E) (b : Y) : Circle ≃ₜ (foot (E := E) ⁻¹' {b}) :=
  ((e.unitChart b (s := {b}) (singleton_subset_iff.mpr (e.at_base b))).trans
    (Homeomorph.uniqueProd _ _)).symm

theorem compact [T2Space X] [CompactSpace Y] : CompactSpace (UnitNormals E) := by
  choose L hc hi hl using fun b => exists_compact_subset
    (e.chart b).open_baseSet (e.at_base b)
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover L
    (fun b _ => mem_interior_iff_mem_nhds.mp (hi b))
  have hk (b : Y) : IsCompact (foot (E := E) ⁻¹' L b) := by
    let := isCompact_iff_compactSpace.mp (hc b)
    exact isCompact_iff_compactSpace.mpr (e.unitChart b (hl b)).symm.compactSpace
  refine ⟨?_⟩
  have he : (univ : Set (UnitNormals E)) = ⋃ b ∈ t, foot ⁻¹' L b := by
    rw [← preimage_iUnion₂,show (⋃ b ∈ t, L b) = univ from eq_univ_of_univ_subset ht]
    rfl
  rw [he]
  exact t.finite_toSet.isCompact_biUnion (fun b _ => hk b)

/-- Frame coordinates separate two different vectors in one fiber. -/
theorem hausdorff [T2Space X] : T2Space (TotalSpace ℂ E) := by
  rw [t2Space_iff_disjoint_nhds]
  intro v w h
  let c := e.chart v.1
  have hv : v ∈ c.source := c.mem_source.mpr (e.at_base v.1)
  by_cases he : w.1 = v.1
  · have hw : w ∈ c.source := c.mem_source.mpr (he.symm ▸ e.at_base v.1)
    have hn : c v ≠ c w := fun hh => h (c.toOpenPartialHomeomorph.injOn hv hw hh)
    exact (c.toOpenPartialHomeomorph.continuousAt hv).tendsto.disjoint
      (disjoint_nhds_nhds.mpr hn) (c.toOpenPartialHomeomorph.continuousAt hw)
  · have hw : w ∈ (e.chart w.1).source := (e.chart w.1).mem_source.mpr (e.at_base w.1)
    exact (c.continuousAt_proj hv).tendsto.disjoint (disjoint_nhds_nhds.mpr (Ne.symm he))
      ((e.chart w.1).continuousAt_proj hw)

theorem continuous_ray : Continuous (fun p : ℝ × UnitNormals E => ray p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let b := foot p.2
  let c := e.chart b
  have hu : p.2.val ∈ c.source := c.mem_source.mpr (e.at_base b)
  have hn : ray p.1 p.2 ∈ c.source := c.mem_source.mpr (e.at_base b)
  apply (c.tendsto_nhds_iff hn).mpr
  refine ⟨e.continuous_foot.continuousAt.comp continuousAt_snd,?_⟩
  have hc : ContinuousAt (fun q : ℝ × UnitNormals E => q.2.val) p :=
    continuousAt_subtypeVal.comp continuousAt_snd
  have hv : ContinuousAt (fun q : ℝ × UnitNormals E => q.1 • (c q.2.val).2) p :=
    continuousAt_fst.smul ((c.toOpenPartialHomeomorph.continuousAt hu).comp
      (f := fun q : ℝ × UnitNormals E => q.2.val) hc).snd
  apply hv.congr_of_eventuallyEq
  filter_upwards [hc.eventually (c.open_source.eventually_mem hu)] with q hq
  exact e.scale b _ _ hq

end NormalFrames

variable [ChartedSpace (H 2) X] [ChartedSpace B (UnitNormals E)]

/-- A smooth tubular chart on an arbitrary neighborhood of the zero
section. The two differentiability conditions are in bundle coordinates,
independently of the choice of Ueda's potential or defining functions. -/
structure LineTube (E : Y → Type) [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [ChartedSpace B (UnitNormals E)] where
  frames : NormalFrames E
  tube : OpenPartialHomeomorph (TotalSpace ℂ E) X
  zero_source : ∀ b, (⟨b,0⟩ : TotalSpace ℂ E) ∈ tube.source
  zero : ∀ b, tube ⟨b,0⟩ = b.val
  joint : ∀ (t : ℝ) (u : UnitNormals E), ray t u ∈ tube.source →
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,H 2) ∞
      (fun p : ℝ × UnitNormals E => tube (ray p.1 p.2)) (t,u)
  inverse : ∀ b, ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞
    (fun x => (frames.chart b (tube.symm x)).2) b.val

namespace LineTube
variable (T : LineTube E)

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace ℂ E)]
    [ChartedSpace (H 2) X] [ChartedSpace B (UnitNormals E)] in
private theorem ray_zero (u : UnitNormals E) :
    ray 0 u = (⟨foot u,0⟩ : TotalSpace ℂ E) := by
  simp [ray]

include T in
private theorem polar (v : TotalSpace ℂ E) : ∃ u : UnitNormals E, ray ‖v.2‖ u = v := by
  obtain ⟨b,w⟩ := v
  by_cases hz : w = 0
  · subst w
    let u := T.frames.fiber b 1
    have hb : foot u.val = b := u.property
    refine ⟨u.val,?_⟩
    change ray ‖(0 : E b)‖ u.val = ⟨b,0⟩
    rw [norm_zero,ray_zero]
    exact congrArg (fun a => (⟨a,0⟩ : TotalSpace ℂ E)) hb
  · let u : UnitNormals E := ⟨⟨b,‖w‖⁻¹ • w⟩,by simp [norm_smul,hz]⟩
    refine ⟨u,?_⟩
    change (⟨b,‖w‖ • ‖w‖⁻¹ • w⟩ : TotalSpace ℂ E) = ⟨b,w⟩
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]

theorem center (u : UnitNormals E) : T.tube (ray 0 u) = (foot u).val := by
  rw [ray_zero,T.zero]

private theorem disjoint {t : ℝ} {u : UnitNormals E} (ht : 0 < t)
    (hu : ray t u ∈ T.tube.source) : T.tube (ray t u) ∉ Y := by
  intro h
  let b : Y := ⟨_,h⟩
  have he := T.tube.injOn hu (T.zero_source b) (T.zero b).symm
  have hz := congrArg (fun n : TotalSpace ℂ E => ‖n.2‖) he
  simp [ray,norm_smul,u.property,abs_of_pos ht,ht.ne'] at hz

private theorem disk {r : ℝ} (hr : 0 < r) :
    Y ∪ {x | ∃ t ∈ Ioo 0 r, ∃ u, T.tube (ray t u) = x} =
      T.tube '' {n | ‖n.2‖ < r} := by
  ext x
  constructor
  · rintro (hx|⟨t,ht,u,rfl⟩)
    · exact ⟨⟨⟨x,hx⟩,0⟩,show ‖(0 : E ⟨x,hx⟩)‖ < r by simpa,T.zero _⟩
    · refine ⟨ray t u,?_,rfl⟩
      change ‖t • u.val.2‖ < r
      simpa [norm_smul,u.property,abs_of_pos ht.1] using ht.2
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu⟩ := T.polar v
    rcases (norm_nonneg v.2).eq_or_lt with h|h
    · rw [← h] at hu
      rw [← hu,T.center]
      exact Or.inl (foot u).property
    · exact Or.inr ⟨‖v.2‖,⟨h,hv⟩,u,congrArg T.tube hu⟩

variable {V : Set X}

private theorem uniform [CompactSpace (UnitNormals E)] (ho : IsOpen V) (hy : Y ⊆ V) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Ico 0 R, ∀ u,
      ray t u ∈ T.tube.source ∧ T.tube (ray t u) ∈ V := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set (UnitNormals E)),
      ray t u ∈ T.tube.source ∧ T.tube (ray t u) ∈ V := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    have hu : ray 0 u ∈ T.tube.source := by rw [ray_zero]; exact T.zero_source _
    have hv : T.tube (ray 0 u) ∈ V := by rw [T.center]; exact hy (foot u).property
    exact (T.frames.continuous_ray.continuousAt.eventually
      (T.tube.open_source.eventually_mem hu)).and
        ((T.joint 0 u hu).continuousAt.eventually (ho.eventually_mem hv))
  obtain ⟨R,hr,hR⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨R,hr,fun t ht u => hR ?_ u trivial⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2

/-- Shrink an arbitrary normal bundle chart into the open set of Ueda's
construction. Compactness makes the new radius independent of the ray. -/
theorem smoothTube [CompactSpace (UnitNormals E)] (ho : IsOpen V) (hy : Y ⊆ V) :
    ∃ P : SmoothTube (UnitNormals E) Y V, P.point = fun t u => T.tube (ray t u) := by
  obtain ⟨R,hr,hR⟩ := T.uniform ho hy
  refine ⟨{
    radius := R
    positive := hr
    point := fun t u => T.tube (ray t u)
    base := foot
    continuous_base := T.frames.continuous_foot
    open_base := T.frames.open_foot
    fiber := T.frames.fiber
    center := T.center
    open_disk := ?_
    contains := hy
    lands := fun t ht u => ⟨(hR t ⟨ht.1.le,ht.2⟩ u).2,
      T.disjoint ht.1 (hR t ⟨ht.1.le,ht.2⟩ u).1⟩
    joint := fun t ht u => T.joint t u (hR t ht u).1 }, rfl⟩
  intro r h
  rw [T.disk h.1]
  apply T.tube.isOpen_image_of_subset_source (isOpen_lt T.frames.continuous_length continuous_const)
  intro v hv
  obtain ⟨u,hu⟩ := T.polar v
  exact hu ▸ (hR ‖v.2‖ ⟨norm_nonneg _,lt_trans hv h.2⟩ u).1

private def component (T : LineTube E) (b : Y) (x : X) := (T.frames.chart b (T.tube.symm x)).2

private theorem vanishes (b : Y) :
    ∀ᶠ x in 𝓝 b.val, x ∈ Y → T.component b x = 0 := by
  let c := T.frames.chart b
  have hl : ∀ᶠ x in 𝓝 b.val, ∀ hx : x ∈ Y, (⟨x,hx⟩ : Y) ∈ c.baseSet := by
    obtain ⟨W,ho,he⟩ := isOpen_induced_iff.mp c.open_baseSet
    have hb : b.val ∈ W := by
      change b ∈ Subtype.val ⁻¹' W
      rw [he]
      exact T.frames.at_base b
    filter_upwards [ho.eventually_mem hb] with x hx
    intro hy
    rw [← he]
    exact hx
  filter_upwards [hl] with x hx hy
  let v : Y := ⟨x,hy⟩
  have h : T.tube.symm x = (⟨v,0⟩ : TotalSpace ℂ E) := by
    exact (congrArg T.tube.symm (T.zero v)).symm.trans (T.tube.left_inv (T.zero_source v))
  rw [component,h,← norm_eq_zero,T.frames.length b _ (c.mem_source.mpr (hx hy))]
  exact norm_zero

private theorem on_ray (u : UnitNormals E) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt (fun t => T.component (foot u) (T.tube (ray t u))) a 0 := by
  let b := foot u
  let c := T.frames.chart b
  have h : u.val ∈ c.source := c.mem_source.mpr (T.frames.at_base b)
  have ha : ‖(c u.val).2‖ = 1 := (T.frames.length b _ h).trans u.property
  refine ⟨(c u.val).2, norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero), ?_⟩
  have hd : HasDerivAt (fun t : ℝ => t • (c u.val).2) (c u.val).2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (c u.val).2
  have h₀ : ray 0 u ∈ T.tube.source := by rw [ray_zero]; exact T.zero_source _
  have hc : Continuous (fun t => ray t u) :=
    T.frames.continuous_ray.comp (continuous_id.prodMk continuous_const)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually (T.tube.open_source.eventually_mem h₀)] with t ht
  rw [component,T.tube.left_inv ht]
  exact T.frames.scale b _ _ h

/-- A ray of the ordinary tubular chart is transverse to every regular
holomorphic defining function. If its last coordinate had derivative
zero, projecting the ray onto the curve would preserve its derivative.
The normal component in the tubular chart has nonzero derivative. -/
theorem transverse (u : UnitNormals E)
    {c : OpenPartialHomeomorph X (ℂ × ℂ)} (hs : (foot u).val ∈ c.source)
    (hf : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) ∞ c (foot u).val)
    (hi : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,H 2) ∞ c.symm (c (foot u).val))
    (hy : ∀ᶠ x in 𝓝 (foot u).val, (c x).2 = 0 ↔ x ∈ Y) :
    deriv (fun t => (c (T.tube (ray t u))).2) 0 ≠ 0 := by
  let b := foot u
  let f := fun t => T.tube (ray t u)
  let z := c ∘ f
  let G := T.component b ∘ c.symm
  have hf₀ : f 0 = b.val := T.center u
  have hz₀ : z 0 = c b.val := congrArg c hf₀
  have hs' : c.symm (c b.val) = b.val := c.left_inv hs
  have hc : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ × ℂ) ∞ c (f 0) := by
    rw [hf₀,contMDiffAt_iff]
    exact ⟨hf.continuousAt,(contMDiffAt_iff.mp hf).2.restrict_scalars ℝ⟩
  have hd : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,H 2) ∞ c.symm (c b.val) := by
    rw [contMDiffAt_iff]
    exact ⟨hi.continuousAt,(contMDiffAt_iff.mp hi).2.restrict_scalars ℝ⟩
  have h₀ : ray 0 u ∈ T.tube.source := by rw [ray_zero]; exact T.zero_source _
  have hp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,H 2) ∞ f 0 :=
    (T.joint 0 u h₀).comp (f := fun t => (t,u)) 0 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hz : DifferentiableAt ℝ z 0 :=
    (contMDiffAt_iff_contDiffAt.mp (hc.comp 0 hp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G (c b.val) := by
    have h' : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ (T.component b) (c.symm (c b.val)) := by
      rw [hs']
      exact T.inverse b
    exact (contMDiffAt_iff_contDiffAt.mp (h'.comp _ hd)).differentiableAt (by simp)
  let P := fun t => ((z t).1,(0 : ℂ))
  have hP₀ : P 0 = c b.val := Prod.ext (show (z 0).1 = (c b.val).1 from congrArg Prod.fst hz₀)
    (hy.self_of_nhds.mpr b.property).symm
  intro hzero
  have h₂ : HasDerivAt (fun t => (z t).2) 0 0 := by
    change deriv (fun t => (z t).2) 0 = 0 at hzero
    exact hzero ▸ hz.snd.hasDerivAt
  have hz' := hz.fst.hasDerivAt.prodMk h₂
  have hp' := hz.fst.hasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  obtain ⟨a,ha,had⟩ := T.on_ray u
  have hf' : Tendsto f (𝓝 0) (𝓝 b.val) := hf₀ ▸ hp.continuousAt.tendsto
  have he : G ∘ z =ᶠ[𝓝 0] T.component b ∘ f := by
    filter_upwards [hf'.eventually (c.open_source.eventually_mem hs)] with t ht
    exact congrArg (T.component b) (c.left_inv ht)
  have hP : Tendsto P (𝓝 0) (𝓝 (c b.val)) := hP₀ ▸ hp'.continuousAt.tendsto
  have hlim : Tendsto (c.symm ∘ P) (𝓝 0) (𝓝 b.val) := by
    have h := hd.continuousAt.tendsto.comp hP
    rwa [hs'] at h
  have hq : G ∘ P =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hlim.eventually (T.vanishes b),hlim.eventually hy,
      hP.eventually (c.open_target.eventually_mem (c.map_source hs))] with t ht hyt hpt
    exact ht (hyt.mp (congrArg Prod.snd (c.right_inv hpt)))
  have hdz := (show HasFDerivAt G (fderiv ℝ G (c b.val)) (z 0) by
    rw [hz₀]; exact hg.hasFDerivAt).comp_hasDerivAt (f := z) 0 hz'
  have hdp := (show HasFDerivAt G (fderiv ℝ G (c b.val)) (P 0) by
    rw [hP₀]; exact hg.hasFDerivAt).comp_hasDerivAt (f := P) 0 hp'
  exact ha ((had.unique (hdz.congr_of_eventuallyEq he.symm)).trans
    ((hdp.congr_of_eventuallyEq hq.symm).unique (hasDerivAt_const _ _)))

end LineTube

/-- Ueda's local expressions on the finite open cover in v7, lines
912–919. The defining functions are last coordinates near the divisor.
No condition here refers to a choice of tubular coordinates. -/
structure UedaCover (Y : Set X) (Φ : X → ℝ) (ℓ : ℕ) where
  count : ℕ
  V : Fin count → Set X
  open_set : ∀ i, IsOpen (V i)
  covers : Y ⊆ ⋃ i, V i
  w : Fin count → X → ℂ
  b : Fin count → X → ℝ
  holomorphic : ∀ i x, x ∈ V i → ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (w i) x
  regular : ∀ i x, x ∈ V i → x ∈ Y → ∃ c : OpenPartialHomeomorph X (ℂ × ℂ),
    x ∈ c.source ∧ ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) ∞ c x ∧
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,H 2) ∞ c.symm (c x) ∧ (w i =ᶠ[𝓝 x] fun y => (c y).2)
  defines : ∀ i x, x ∈ V i → (w i x = 0 ↔ x ∈ Y)
  smooth : ∀ i x, x ∈ V i → ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (b i) x
  positive : ∀ i x, x ∈ V i → 0 < b i x
  one : ∀ i x, x ∈ V i → x ∈ Y → b i x = 1
  formula : ∀ i x, x ∈ V i → x ∉ Y → Φ x = (‖w i x‖ ^ (2 * ℓ))⁻¹ * b i x

variable {Φ : X → ℝ} {ℓ : ℕ}

theorem UedaCover.smoothOff (D : UedaCover Y Φ ℓ) (x : X) (hx : x ∈ (⋃ i, D.V i) \ Y) :
    SmoothAt (H 2) Φ x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  have hw := Patching.real_smooth (D.holomorphic i x hi)
  have hz : D.w i x ≠ 0 := mt (D.defines i x hi).mp hx.2
  have hp : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ ^ (2 * ℓ))⁻¹) (D.w i x) :=
    ((contDiffAt_id.norm ℝ hz).pow _).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  apply Coordinates.smooth_pull
  apply ((hp.contMDiffAt.comp x hw).mul (D.smooth i x hi)).congr_of_eventuallyEq
  filter_upwards [(D.open_set i).eventually_mem hi,hw.continuousAt.eventually
    (isOpen_ne.eventually_mem hz)] with y hy hy'
  exact D.formula i y hy (mt (D.defines i y hy).mpr hy')

/-- The finite local data give all inputs for the radial construction.
The normal line bundle chart can be chosen before the potential. -/
theorem LineTube.potential [T2Space X]
    (T : LineTube E) (hc : IsCompact Y) (hy : IsConnected Y)
    {ρ : X → ℝ} (hz : {x | ρ x = 0} = Y)
    (D : UedaCover Y Φ ℓ) (hℓ : 0 < ℓ)
    (hp : ∀ x ∈ (⋃ i, D.V i) \ Y, ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ x) v) :
    SmoothTubularPotential ρ := by
  let : T2Space (TotalSpace ℂ E) := T.frames.hausdorff
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hc
  let : CompactSpace (UnitNormals E) := T.frames.compact
  obtain ⟨P,hP⟩ := T.smoothTube (isOpen_iUnion D.open_set) D.covers
  unfold SmoothTubularPotential
  rw [hz]
  refine ⟨hy,UnitNormals E,_,inferInstance,inferInstance,_,_,Φ,ℓ,P,hℓ,?_,D.smoothOff,hp⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine ⟨D.w i,D.b i,D.holomorphic i x hi,D.smooth i x hi,D.positive i x hi,
    D.one i x hi,?_,?_⟩
  · intro u hu
    change P.point 0 u = x at hu
    simp only [hP,T.center] at hu
    change deriv (fun t => D.w i (P.point t u)) 0 ≠ 0
    rw [hP]
    subst x
    obtain ⟨c,hs,hf,hd,he⟩ := D.regular i _ hi (foot u).property
    have h₀ : ray 0 u ∈ T.tube.source := by simp [ray]; exact T.zero_source _
    have hl : Tendsto (fun t => T.tube (ray t u)) (𝓝 0) (𝓝 (foot u).val) := by
      rw [← T.center]
      exact ((T.joint 0 u h₀).continuousAt.comp
        (f := fun t => (t,u)) (continuousAt_id.prodMk_nhds continuousAt_const)).tendsto
    have he' : (fun t => D.w i (T.tube (ray t u))) =ᶠ[𝓝 0]
        (fun t => (c (T.tube (ray t u))).2) := hl.eventually he
    rw [he'.deriv_eq]
    apply T.transverse u hs hf hd
    filter_upwards [he,(D.open_set i).eventually_mem hi] with y heq hyv
    rw [← heq]
    exact D.defines i y hyv
  · filter_upwards [(D.open_set i).eventually_mem hi] with y hy'
    exact ⟨D.defines i y hy',D.positive i y hy',D.formula i y hy'⟩

/-- Representatives modulo the two periods of the elliptic curve in v7. -/
private theorem square_bound (w : ℂ) :
    w - ⌊w.re⌋ • (1 : ℂ) - ⌊w.im⌋ • Complex.I ∈ Metric.closedBall (0 : ℂ) 2 := by
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [zsmul_eq_mul,mul_one,Complex.sub_re,Complex.sub_im,Complex.intCast_re,
    Complex.intCast_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,sub_zero]
  change |Int.fract w.re| + |Int.fract w.im| ≤ 2
  rw [abs_of_nonneg (Int.fract_nonneg _),abs_of_nonneg (Int.fract_nonneg _)]
  exact (add_le_add (Int.fract_lt_one _).le (Int.fract_lt_one _).le).trans (by norm_num)

/-- The square lattice generated by the two fundamental periods. -/
def squareLattice : AddSubgroup ℂ := AddSubgroup.closure {1,Complex.I}

/-- The topological identification of the curve with the elliptic curve
of lines 816–820. -/
def SquareCurve (Y : Set X) : Prop := Nonempty ((ℂ ⧸ squareLattice) ≃ₜ Y)

omit [ChartedSpace (H 2) X] in
theorem SquareCurve.geometry (h : SquareCurve Y) : IsCompact Y ∧ IsConnected Y := by
  obtain ⟨e⟩ := h
  let q := QuotientAddGroup.mk' squareLattice
  let p := Subtype.val ∘ e ∘ q
  have hp : Continuous p := continuous_subtypeVal.comp
    (e.continuous.comp QuotientAddGroup.continuous_mk)
  have hper (a : ℂ) (ha : a ∈ squareLattice) : Function.Periodic p a := by
    have he : q a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
    intro x
    simp only [p,Function.comp_apply,map_add,he,add_zero]
  have h₁ := hper 1 (AddSubgroup.subset_closure (by simp))
  have hi := hper Complex.I (AddSubgroup.subset_closure (by simp))
  have hr : range p = Y := by
    refine Subset.antisymm (range_subset_iff.mpr fun x => (e (q x)).property) ?_
    intro y hy
    obtain ⟨w,hw⟩ := QuotientAddGroup.mk'_surjective squareLattice (e.symm ⟨y,hy⟩)
    exact ⟨w,congrArg Subtype.val ((congrArg e hw).trans (e.apply_symm_apply _))⟩
  rw [← hr]
  refine ⟨?_,isConnected_range hp⟩
  have he : range p = p '' Metric.closedBall (0 : ℂ) 2 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨w,rfl⟩
    exact ⟨_,square_bound w,(hi.sub_zsmul_eq _).trans (h₁.sub_zsmul_eq _)⟩
  rw [he]
  exact (isCompact_closedBall _ _).image hp

/-- A trivialization of a positive tensor power in the suspension,
written on the universal cover with multipliers 1 and λ. -/
def TorsionNormal (z : Circle) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ w, f w ≠ 0) ∧
    Function.Periodic f 1 ∧ ∀ w, f (w + Complex.I) = (z : ℂ) ^ m * f w

/-- The criterion in lines 841–843. The unitary factors make the norm
of a lifted section periodic in both lattice directions. -/
theorem torsionNormal_iff (z : Circle) : TorsionNormal z ↔ RootParameter z := by
  constructor
  · rintro ⟨m,hm,f,hf,hn,h₁,hi⟩
    have hp : Function.Periodic (fun w => ‖f w‖) 1 := fun w => congrArg norm (h₁ w)
    have hq : Function.Periodic (fun w => ‖f w‖) Complex.I := by
      intro w
      simp [hi,norm_pow]
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    have hb : Bornology.IsBounded (range f) := by
      apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset
      rintro _ ⟨w,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      have he := (hq.sub_zsmul_eq (x := w - ⌊w.re⌋ • (1 : ℂ)) ⌊w.im⌋).trans
        (hp.sub_zsmul_eq ⌊w.re⌋)
      exact he.ge.trans (hC _ (square_bound w))
    have h := hi 0
    rw [hf.apply_eq_apply_of_bounded hb (0 + Complex.I) 0] at h
    have hz : (z : ℂ) ^ m = 1 := mul_right_cancel₀ (hn 0) (h.symm.trans (one_mul _).symm)
    refine ⟨m,hm,?_⟩
    exact Subtype.ext (by simpa using hz)
  · rintro ⟨m,hm,hz⟩
    refine ⟨m,hm,fun _ => 1,differentiable_const _,fun _ => one_ne_zero,fun _ => rfl,?_⟩
    intro w
    simpa using (congrArg (fun a : Circle => (a : ℂ)) hz).symm

/-- The fiber after restriction is an open disk bundle in the normal
line, with unitary frames. This choice is independent of finite type. -/
def HasLineTube (Y : Set X) : Prop :=
  ∃ (E : Y → Type) (_ : ∀ b, NormedAddCommGroup (E b)) (_ : ∀ b, NormedSpace ℝ (E b))
    (_ : TopologicalSpace (TotalSpace ℂ E))
    (_ : ChartedSpace B (UnitNormals E)) (T : LineTube E) (R : ℝ),
    0 < R ∧ T.tube.source = {n | ‖n.2‖ < R} ∧ T.tube.target = univ

/-- The fiber was restricted to an open disk bundle in lines 860–867.
This gives the connectedness and noncompactness used in Theorem 1.2. -/
theorem HasLineTube.surface (ht : HasLineTube Y) (he : SquareCurve Y) :
    ConnectedSpace X ∧ NoncompactSpace X := by
  obtain ⟨E,n,r,t,c,T,R,hR,hs,ht⟩ := ht
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp he.geometry.2
  let : ConnectedSpace (UnitNormals E) := Collar.circleBundle_connected
    foot T.frames.continuous_foot T.frames.open_foot T.frames.fiber
  have length (a : ℝ) (ha : 0 ≤ a) (u : UnitNormals E) : ‖(ray a u).2‖ = a := by
    simp [ray,norm_smul,u.property,abs_of_nonneg ha]
  have hS : (fun p : ℝ × UnitNormals E => ray p.1 p.2) '' (Ico 0 R ×ˢ univ) =
      T.tube.source := by
    rw [hs]
    ext v
    constructor
    · rintro ⟨⟨a,u⟩,⟨ha,_⟩,rfl⟩
      exact (length a ha.1 u).trans_lt ha.2
    · intro hv
      obtain ⟨u,hu⟩ := T.polar v
      exact ⟨(‖v.2‖,u),⟨⟨norm_nonneg _,hv⟩,trivial⟩,hu⟩
  constructor
  · have hc := ((isConnected_Ico hR).prod isConnected_univ).image _
      T.frames.continuous_ray.continuousOn
    rw [hS] at hc
    have hu := hc.image _ T.tube.continuousOn
    rw [T.tube.image_source_eq_target,ht] at hu
    exact connectedSpace_iff_univ.mpr hu
  · constructor
    intro hk
    rw [← ht] at hk
    have h := hk.image_of_continuousOn T.tube.continuousOn_symm
    rw [T.tube.symm_image_target_eq_source] at h
    have hi := h.image T.frames.continuous_length
    have hl : (fun v : TotalSpace ℂ E => ‖v.2‖) '' T.tube.source = Ico 0 R := by
      rw [hs]
      ext a
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨norm_nonneg _,hv⟩
      · intro ha
        obtain ⟨u⟩ := (inferInstance : Nonempty (UnitNormals E))
        exact ⟨ray a u,(length a ha.1 u).trans_lt ha.2,length a ha.1 u⟩
    rw [hl] at hi
    exact hR.not_ge (isClosed_Ico_iff.mp hi.isClosed)

/-- The finite-type input from the quoted construction of Ueda. -/
def UedaPotential (Y : Set X) : Prop :=
  ∃ (Φ : X → ℝ) (ℓ : ℕ) (D : UedaCover Y Φ ℓ), 0 < ℓ ∧
    ∀ x ∈ (⋃ i, D.V i) \ Y, ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ x) v

theorem UedaPotential.tubular [T2Space X] {ρ : X → ℝ} (h : UedaPotential Y)
    (he : SquareCurve Y) (ht : HasLineTube Y) (hz : {x | ρ x = 0} = Y) :
    SmoothTubularPotential ρ := by
  obtain ⟨E,n,r,t,c,T,-,-,-,-⟩ := ht
  obtain ⟨Φ,ℓ,D,hℓ,hp⟩ := h
  exact T.potential he.geometry.1 he.geometry.2 hz D hℓ hp

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)] [∀ z, ChartedSpace (H 2) (F z)]
    {K : Type} [TopologicalSpace K]

/-- Theorem 1.2 with ordinary normal bundle charts, the finite open
cover of Ueda's construction, and the nontorsion criterion. -/
theorem theorem_1_2_of_suspension_data [∀ z, T2Space (F z)]
    (D : ClosedTubes F K) (finiteType flat : Circle → Prop)
    (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)
    (hc : ∀ z, SquareCurve (D.curve z)) (hn : ∀ z, HasLineTube (D.curve z))
    (ht : JointTransport D)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → UedaPotential (D.curve z))
    (hInfinite : ∀ z, ¬ TorsionNormal z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ {x | D.radius z x = 0} ⊆ V ∧
      ∀ U, Candidate (D.radius z) StrongBoundary U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (D.radius z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧ ClassGamma finiteType flat z ∧
      HasBasis (D.radius z) StrongBoundary ∧ BoundedPSH (D.radius z) (pshOn z)} := by
  have hd := theorem_1_2_of_joint_transport D finiteType flat pshOn ht hFinite
    (fun z hz => (hUeda z hz).tubular (hc z) (hn z) (D.zero_set z))
    (fun z hz => hInfinite z (mt (torsionNormal_iff z).mp hz)) hFlat hKOiii hKO
  apply hd.mono
  intro z hz
  obtain ⟨hc',hn'⟩ := (hn z).surface (hc z)
  exact ⟨hz.1,mt (torsionNormal_iff z).mp hz.1,hc',hn',hz.2⟩

end DivisorNeighborhoods.Gamma
