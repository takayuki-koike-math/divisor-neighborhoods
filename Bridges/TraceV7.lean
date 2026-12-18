module

public import Bridges.LectureLevels
public import Bridges.RegularValues
public import Bridges.EdgeConnection
public import DivisorNeighborhoods.Levels

/-!
# The Levi-flat neighborhood basis at the end of Theorem 1.1

On the domain Ω, use the square of the length of the canonical section.
A regular sublevel chart selects the part of the level that bounds the
connected component through Y. The logarithm of the squared length gives
a pluriharmonic defining equation in those charts.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf
open Kahler Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 210000

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    {ρ : X → ℝ} {x y : X} {U Y : Set X} {s : ℝ}

private theorem local_half_ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph X (ℝ × F)) (hx : x ∈ e.source) (hz : e x = 0)
    (hu : e.source ⊆ U) (he : ∀ z ∈ e.source, (e z).1 = ρ z - s) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ (U ∩ {z | ρ z < s})) ∧
      W ∩ {z | ρ z = s} ⊆ closure (W ∩ (U ∩ {z | ρ z < s})) := by
  have h0 := e.map_source hx
  rw [hz] at h0
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h0)
  let B := Metric.ball (0 : ℝ × F) r
  let N := (Iio (0 : ℝ)) ×ˢ (univ : Set F)
  have hBN : B ∩ N ⊆ e.target := inter_subset_left.trans hr'
  let W := e.symm '' B
  have hm : x ∈ W := ⟨e x, hz.symm ▸ Metric.mem_ball_self hr,e.left_inv hx⟩
  have hW : IsOpen W := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hr'
  have hset : W ∩ (U ∩ {z | ρ z < s}) = e.symm '' (B ∩ N) := by
    ext z
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,_,hl⟩
      have he' := he _ (e.map_target (hr' hv))
      rw [e.right_inv (hr' hv)] at he'
      exact ⟨v,⟨hv,he'.trans_lt (sub_neg.mpr hl),mem_univ _⟩,rfl⟩
    · rintro ⟨v,⟨hv,hl⟩,rfl⟩
      have hv' := e.map_target (hr' hv)
      have he' := he _ hv'
      rw [e.right_inv (hr' hv)] at he'
      exact ⟨⟨v,hv,rfl⟩,hu hv',sub_neg.mp (he' ▸ (show v.1 < 0 from hl.1))⟩
  refine ⟨W,hW,hm,?_,?_⟩
  · rw [hset]
    have hc : Convex ℝ N := (convex_Iio (0:ℝ)).prod convex_univ
    exact ((convex_ball _ _).inter hc).isPreconnected.image _ (e.continuousOn_symm.mono hBN)
  · rw [hset]
    rintro _ ⟨⟨v,hv,rfl⟩,hl⟩
    have he' := he _ (e.map_target (hr' hv))
    change ρ (e.symm v) = s at hl
    rw [e.right_inv (hr' hv),hl,sub_self] at he'
    apply (e.continuousAt_symm (hr' hv)).continuousWithinAt.mem_closure_image
    apply Metric.isOpen_ball.inter_closure
    refine ⟨hv,?_⟩
    rw [show N = Iio (0 : ℝ) ×ˢ (univ : Set F) from rfl,closure_prod_eq,closure_Iio,closure_univ]
    exact ⟨he'.le,mem_univ _⟩

private theorem local_level [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    (ho : IsOpen U) (hs : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ ρ)
    (hx : x ∈ frontier (connectedComponentIn (U ∩ {z | ρ z < s}) y))
    (hi : x ∈ U) (hr : diff (H n) ρ x ≠ 0)
    (hl : frontier (connectedComponentIn (U ∩ {z | ρ z < s}) y) ⊆ {z | ρ z = s}) :
    ∀ᶠ z in 𝓝 x, z ∈ frontier (connectedComponentIn (U ∩ {z | ρ z < s}) y) ↔ ρ z = s := by
  let : IsManifold 𝓘(ℝ,H n) ∞ X := Gluing.real_manifold (H n) X
  let c := chartAt (H n) x
  have hc : x ∈ c.source := mem_chart_source _ _
  let V := c.target ∩ c.symm ⁻¹' U
  have hv : IsOpen V := c.symm.isOpen_inter_preimage ho
  have hxc : c x ∈ V := ⟨c.map_source hc,show c.symm (c x) ∈ U from (c.left_inv hc).symm ▸ hi⟩
  have hf : ContDiffOn ℝ ∞ (localFn (H n) ρ x) V := by
    have he : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact ((hs.comp_contMDiffOn he).mono inter_subset_left).contDiffOn
  have hsur : Function.Surjective (diff (H n) ρ x) := by
    obtain ⟨v,hv'⟩ : ∃ v, diff (H n) ρ x v ≠ 0 := by
      by_contra! h
      exact hr (ContinuousLinearMap.ext h)
    intro r
    exact ⟨(r / diff (H n) ρ x v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv']⟩
  obtain ⟨e,he,heV,he0,hfst,_⟩ :=
    ANNS.SubmersionCoordinates.exists_normalForm hv hf hxc hsur
  have hcu : (c.trans e).source ⊆ U := by
    intro z hz
    have hz' : c.symm (c z) ∈ U := (heV hz.2).2
    rwa [c.left_inv hz.1] at hz'
  have hce (z : X) (hz : z ∈ (c.trans e).source) :
      (c.trans e z).1 = ρ z - s := by
    change (e (c z)).1 = _
    rw [hfst,localFn_center,show ρ x = s from hl hx]
    exact congrArg (fun q => ρ q - s) (c.left_inv hz.1)
  obtain ⟨W,hW,hw,hside,happroach⟩ :=
    local_half_ball (c.trans e) ⟨hc,he⟩ he0 hcu hce
  have hdis : Disjoint {z | ρ z = s} (U ∩ {z | ρ z < s}) :=
    Set.disjoint_left.mpr fun z hz hz' => (show ρ z < s from hz'.2).ne hz
  have hEq := Levels.frontier_eq_level_in_chart hx hW hw hside happroach hdis hl
  filter_upwards [hW.eventually_mem hw] with z hz
  simpa only [mem_inter_iff,mem_ofPred_eq,and_iff_right hz] using Set.ext_iff.mp hEq z

variable {A : Atlas X} (h : A.Pure n)

private theorem log_frontier (V : Set X)
    (hp : 0 < s)
    (hs : letI := h.charted
          ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ ρ)
    (hr : letI := h.charted
          RegularValue (H n) ρ univ s)
    (hz : letI := h.charted
          ∀ x, 0 < ρ x → levi (H n) (fun z => -Real.log (ρ z)) x = 0)
    (hl : ∀ x ∈ frontier V, ∀ᶠ z in 𝓝 x, z ∈ frontier V ↔ ρ z = s) :
    SmoothHypersurface A (frontier V) ∧ LeviLeaf.Flat A (frontier V) := by
  let := h.charted
  let := h.complex ∞
  let P := {x | 0 < ρ x}
  let f := fun x => -Real.log (ρ x)
  have ho : IsOpen P := isOpen_lt continuous_const hs.continuous
  have hf : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f P := by
    intro x hx
    have hd : ContDiffAt ℝ ∞ Real.log (ρ x) := Real.contDiffAt_log.mpr (show 0 < ρ x from hx).ne'
    exact (hd.contMDiffAt.comp x (hs x)).neg.contMDiffWithinAt
  have he (x : X) (hx : x ∈ P) : f x = -Real.log s ↔ ρ x = s := by
    rw [show f x = -Real.log (ρ x) from rfl, neg_inj]
    exact ⟨fun h' => Real.log_injOn_pos hx hp h',fun h' => congrArg Real.log h'⟩
  have hr' : RegularValue (H n) f P (-Real.log s) := by
    rintro x ⟨hx,hx'⟩
    let c := chartAt (H n) x
    have hc : localFn (H n) ρ x (c x) = ρ x := localFn_center ρ x
    have hne : localFn (H n) ρ x (c x) ≠ 0 := hc ▸ (show 0 < ρ x from hx).ne'
    have htρ : SmoothAt (H n) ρ x := Coordinates.smooth_pull (hs x)
    have hd := htρ.two.differentiableAt (by simp)
    have ht : diff (H n) f x = -((ρ x)⁻¹ • diff (H n) ρ x) := by
      have hf' := (hd.hasFDerivAt.log hne).neg.fderiv
      rw [hc] at hf'
      exact hf'
    rw [ht]
    exact neg_ne_zero.mpr (smul_ne_zero (inv_ne_zero (show 0 < ρ x from hx).ne')
      (hr x ⟨mem_univ _, (he x hx).mp hx'⟩))
  have hchart (b : Chart X) (hb : A.Admits b) (y : H b.dim)
      (hy : y ∈ hypersurface b.e (frontier V)) :
      ∃ r, Defines (hypersurface b.e (frontier V)) ⊤ r y ∧ FlatAt r y := by
    obtain ⟨m,c⟩ := b
    have hh : m = n := (Atlas.dim_eq hb (c.map_target hy.1)).symm.trans (h _)
    subst m
    let x := c.symm y
    have hx : x ∈ frontier V := hy.2
    have hxs := (hl x hx).self_of_nhds.mp hx
    have hxp : x ∈ P := hp.trans_eq hxs.symm
    have hfx : SmoothAt (H n) f x := Coordinates.smooth_pull (hf.contMDiffAt (ho.mem_nhds hxp))
    have hzero : TangentialZero (H n) f x := by
      intro v _ w
      rw [show levi (H n) f x = 0 from hz x hxp]; rfl
    have hd := Lecture.defines_at_center ho hf hr' (x := x) ⟨hxp,(he x hxp).mpr hxs⟩
    let d := chartAt (H n) x
    have hxd : x ∈ d.source := mem_chart_source _ _
    have ht : y ∈ (between c (h.coord x)).source := ⟨hy.1,h.mem x⟩
    refine ⟨_,Lecture.defining_transition hb (h.admitted x) ht ?_
      (Lecture.flatAt_equation hfx hzero (-Real.log s))⟩
    refine ⟨⟨d.map_source hxd,show d.symm (d x) ∈ frontier V from (d.left_inv hxd).symm ▸ hx⟩,
      hd.regularity,?_,hd.regular⟩
    have ht' := (d.continuousAt_symm (d.map_source hxd)).tendsto
    rw [d.left_inv hxd] at ht'
    filter_upwards [ht'.eventually (hl x hx),ht'.eventually (ho.eventually_mem hxp),
      hd.zeroSet] with z h₁ h₂ h₃
    rw [← h₃]
    change z ∈ d.target ∧ d.symm z ∈ frontier V ↔
      z ∈ d.target ∧ d.symm z ∈ P ∧ f (d.symm z) = -Real.log s
    rw [and_iff_right h₂,he _ h₂,h₁]
  constructor
  · intro b hb y hy
    obtain ⟨r,hd,_⟩ := hchart b hb y hy
    exact ⟨r,hd⟩
  · intro b hb y hy
    obtain ⟨r,hd,hf'⟩ := hchart b hb y hy
    exact ⟨r,smooth_defines hd,hf'⟩

variable [T2Space X] [SigmaCompactSpace X]

/-- The last paragraph of the proof of Theorem 1.1, in the ambient
domain Ω. The input metric has zero curvature on Ω. All regular values,
components and Levi-flat boundary charts are constructed in the proof. -/
theorem levi_flat_basis (hk : IsCompact Y) (hy : IsConnected Y)
    {J : Type} {W : J → Set X} (cover : ∀ x : X, ∃ i, x ∈ W i) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W} (_D : Equations Y L)
      (g : Reference L), (∀ x, g.curvature cover x = 0) →
    (𝓝ˢ Y).HasBasis (fun V : Set X => IsOpen V ∧ IsConnected V ∧ Y ⊆ V ∧
      IsCompact (closure V) ∧ IsCompact (frontier V) ∧
      SmoothHypersurface A (frontier V) ∧ LeviLeaf.Flat A (frontier V)) id := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H n) ∞ X := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (H n) X
  intro L D g hflat
  let r := fun x => g.radius cover D x ^ 2
  have hn (x : X) : 0 ≤ r x := sq_nonneg _
  have hz (x : X) : r x = 0 ↔ x ∈ Y := by
    obtain ⟨i,hi⟩ := cover x
    rw [show r x = _ from g.radius_sq cover D hi, mul_eq_zero,
      or_iff_right (g.pos _ _ hi).ne',sq_eq_zero_iff,norm_eq_zero,D.support i x hi]
  have hs : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ r := by
    intro x
    obtain ⟨i,hi⟩ := cover x
    have hr := (g.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi)
    have hw := Patching.real_smooth ((D.hol i).contMDiffAt ((L.isOpen i).mem_nhds hi))
    have hn' : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (D.w i x) := contDiffAt_id.norm_sq ℂ
    apply (hr.mul (hn'.contMDiffAt.comp x hw)).congr_of_eventuallyEq
    filter_upwards [(L.isOpen i).eventually_mem hi] with y hiy
    exact g.radius_sq cover D hiy
  have he (x : X) (hp : 0 < r x) :
      levi (H n) (fun z => -Real.log (r z)) x = 0 := by
    have hx : x ∉ Y := mt (hz x).mpr hp.ne'
    exact (g.curvature_off cover D hx).symm.trans (hflat x)
  constructor
  intro N
  constructor
  · intro hN
    obtain ⟨O,hO,hYO,hON⟩ := mem_nhdsSet_iff_exists.mp hN
    obtain ⟨W',hW,hYW,hWc⟩ := exists_isOpen_superset_and_isCompact_closure hk
    let U := O ∩ W'
    have hU : IsOpen U := hO.inter hW
    have hYU : Y ⊆ U := subset_inter hYO hYW
    have hc : IsCompact (closure U) :=
      hWc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
    obtain ⟨a,ha,hbound⟩ := Levels.frontier_lower_bound hc hU hYU hs.continuous hn hz
    obtain ⟨ε,⟨hε,hlt⟩,hreg⟩ := (regular_dense isOpen_univ hs.contMDiffOn).inter_open_nonempty
      (Ioo 0 a) isOpen_Ioo (nonempty_Ioo.mpr ha)
    obtain ⟨y,hyy⟩ := hy.nonempty
    let V := connectedComponentIn (U ∩ {z | r z < ε}) y
    obtain ⟨ho,hcon,hsub,hc',hin,hlevel⟩ :=
      Levels.component_at_level hU hc hy hYU hs.continuous hz hε
        (fun z hz' => hlt.trans_le (hbound z hz')) hyy
    refine ⟨V,⟨ho,hcon,hsub,hc',hc'.of_isClosed_subset isClosed_frontier
      frontier_subset_closure,?_⟩,subset_closure.trans (hin.trans (inter_subset_left.trans hON))⟩
    apply log_frontier h V hε hs hreg he
    intro x hx
    exact local_level hU hs hx (hin hx.1) (hreg x ⟨mem_univ _,hlevel hx⟩) hlevel
  · rintro ⟨V,⟨ho,_,hsub,_⟩,hin⟩
    exact mem_nhdsSet_iff_exists.mpr ⟨V,ho,hsub,hin⟩

end DivisorNeighborhoods.Trace
