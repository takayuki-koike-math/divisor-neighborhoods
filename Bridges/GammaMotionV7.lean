module

public import Bridges.GammaNormalV7

/-!
# The metric radius and smooth motion in v7 Lemma 3.1

The radial second derivative is continuous by joint smoothness of
ordinary tubular coordinates. In submersion charts the transported
first and Levi derivatives are obtained by restriction to the fiber.
The same rescaling of the metric gives compact unit sublevels in
every fiber over the unit circle.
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

local notation "B" => (Fin 3 → ℝ)

private theorem alongRay {f : ℝ × B → ℝ} {p : ℝ × B} (h : DifferentiableAt ℝ f p) :
    deriv (fun t => f (t,p.2)) p.1 = fderiv ℝ f p (1,0) :=
  (h.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private theorem rayVariation {f : ℝ × B → ℝ} {p : ℝ × B}
    (h : ContDiffAt ℝ ∞ f p) :
    ContinuousAt (fun q : ℝ × B => deriv (deriv (fun t => f (t,q.2))) q.1) p := by
  let D := fun x => fderiv ℝ f x (1,0)
  have h₂ : ContDiffAt ℝ 2 f p := h.of_le (by simp)
  have h₁ : ContDiffAt ℝ 1 D p :=
    (h₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hc : ContinuousAt (fun q => fderiv ℝ D q (1,0)) p :=
    (h₁.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [h₂.eventually (by simp), h₁.eventually (by simp)] with q hq hd
  have he : deriv (fun t => f (t,q.2)) =ᶠ[𝓝 q.1] fun t => D (t,q.2) := by
    have ht : ContinuousAt (fun s => (s,q.2)) q.1 := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [ht.eventually (hq.eventually (by simp))] with s hs
    exact alongRay (hs.differentiableAt (by simp))
  exact he.deriv_eq.trans (alongRay (hd.differentiableAt (by simp)))

variable {S : Type} [TopologicalSpace S] [ChartedSpace B S]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X] {Y V : Set X}

/-- Real smoothness of the ordinary tube, jointly in the signed radius
and the point of the three-dimensional normal circle bundle. -/
structure SmoothTube (S : Type) [TopologicalSpace S] [ChartedSpace B S] (Y V : Set X) where
  radius : ℝ
  positive : 0 < radius
  point : ℝ → S → X
  base : S → Y
  continuous_base : Continuous base
  open_base : IsOpenMap base
  fiber : ∀ b : Y, Circle ≃ₜ (base ⁻¹' {b})
  center : ∀ u, point 0 u = (base u).val
  open_disk : ∀ r ∈ Ioo 0 radius, IsOpen (Y ∪ {x | ∃ t ∈ Ioo 0 r, ∃ u, point t u = x})
  contains : Y ⊆ V
  lands : ∀ t ∈ Ioo 0 radius, ∀ u, point t u ∈ V \ Y
  joint : ∀ t ∈ Ico 0 radius, ∀ u, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,H 2) ∞
    (fun p : ℝ × S => point p.1 p.2) (t,u)

variable (T : SmoothTube S Y V)

theorem SmoothTube.variation (f : X → ℝ) (u : S)
    (hf : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ f (T.point 0 u)) :
    ContinuousAt (fun p : ℝ × S =>
      deriv (deriv (fun t => f (T.point t p.2))) p.1) (0,u) := by
  let e := chartAt B u
  have h := hf.comp (0,u) (T.joint 0 ⟨le_rfl,T.positive⟩ u)
  have hg : ContDiffWithinAt ℝ ∞ (fun p : ℝ × B => f (T.point p.1 (e.symm p.2)))
      (range (𝓘(ℝ).prod 𝓘(ℝ,B))) (0,e u) :=
    (contMDiffAt_iff.mp h).2
  have hr : range (𝓘(ℝ).prod 𝓘(ℝ,B)) = univ := by
    ext p
    exact iff_of_true ⟨(p.1,p.2),rfl⟩ (mem_univ p)
  rw [hr,contDiffWithinAt_univ] at hg
  have hu : u ∈ e.source := mem_chart_source B u
  have hc : ContinuousAt (fun p : ℝ × S => (p.1,e p.2)) (0,u) :=
    continuousAt_fst.prodMk_nhds ((e.continuousAt hu).comp continuousAt_snd)
  apply ((rayVariation hg).comp (f := fun p : ℝ × S => (p.1,e p.2)) hc).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (p := ((0 : ℝ),u)) (e.open_source.mem_nhds hu)] with p hp
  change _ = deriv (deriv (fun t => f (T.point t (e.symm (e p.2))))) p.1
  rw [e.left_inv hp]

/-- Both continuity of the second derivative on the zero section and
smoothness of each individual ray follow from joint smoothness. -/
def SmoothTube.toNormalTube : NormalTube S Y V where
  radius := T.radius
  positive := T.positive
  point := T.point
  base := T.base
  continuous_base := T.continuous_base
  open_base := T.open_base
  fiber := T.fiber
  center := T.center
  continuous := fun p hp => (T.joint p.1 hp.1 p.2).continuousAt.continuousWithinAt
  open_disk := T.open_disk
  contains := T.contains
  lands := T.lands
  smooth := fun t ht u => (T.joint t ht u).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  variation := T.variation

/-- The finite-type data before applying the radial normalization in
Lemma 3.1. The tubular coordinates may be independent of the potential. -/
def SmoothTubularPotential (ρ : X → ℝ) : Prop :=
  IsConnected {x | ρ x = 0} ∧ ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S)
    (_ : T2Space S) (_ : ChartedSpace B S) (V : Set X) (Φ : X → ℝ) (ℓ : ℕ)
    (T : SmoothTube S {x | ρ x = 0} V), 0 < ℓ ∧ T.toNormalTube.LocalEquations Φ ℓ ∧
    (∀ x ∈ V \ {x | ρ x = 0}, SmoothAt (H 2) Φ x) ∧
    ∀ x ∈ V \ {x | ρ x = 0}, ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ x) v

theorem SmoothTubularPotential.toTubularPotential {ρ : X → ℝ} (h : SmoothTubularPotential ρ) :
    TubularPotential ρ := by
  obtain ⟨hY,S,t,k,s,c,V,Φ,ℓ,T,hℓ,he,hs,hp⟩ := h
  exact ⟨hY,S,t,k,s,V,Φ,ℓ,T.toNormalTube,hℓ,he,hs,hp⟩

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    [∀ z, ChartedSpace (H 2) (F z)] {z : Circle}

/- In the submersion charts of the suspension, the variation of the
Levi form only involves the ordinary Hessian on the total space. -/

private theorem sliceEntries {f : ℂ × H 2 → ℝ} {s : ℂ}
    {φ : H 2 → H 2} {w : H 2} (ha : AnalyticAt ℂ φ w)
    (hb : Function.Bijective (fderiv ℂ φ w)) (hf : ContDiffAt ℝ 2 f (s,φ w))
    {r : H 2 → ℝ} (hr : r =ᶠ[𝓝 w] fun y => f (s,φ y)) :
    ∃ A : H 2 ≃ₗ[ℂ] H 2, ∀ v : H 2,
      fderiv ℝ r w (A v) = fderiv ℝ f (s,φ w) (0,v) ∧
      thetaEntry (Connection.ddc r w) (A v) =
        thetaEntry (Connection.ddc f (s,φ w)) (0,v) := by
  let j := fun y => (s,φ y)
  have hj : AnalyticAt ℂ j w := analyticAt_const.prod ha
  let L := LinearEquiv.ofBijective (fderiv ℂ φ w).toLinearMap hb
  have hd (v : H 2) : fderiv ℝ j w (L.symm v) = (0,v) := by
    have h :=
      ((hasFDerivAt_const (𝕜 := ℂ) s w).prodMk ha.differentiableAt.hasFDerivAt).restrictScalars ℝ
    rw [show fderiv ℝ j w = _ from h.fderiv]
    exact Prod.ext rfl (L.apply_symm_apply v)
  refine ⟨L.symm, fun v => ?_⟩
  change r =ᶠ[𝓝 w] f ∘ j at hr
  have hf' : ContDiffAt ℝ 2 f (j w) := hf
  constructor
  · rw [hr.fderiv_eq, fderiv_comp w (hf'.differentiableAt (by simp))
      hj.restrictScalars.differentiableAt,ContinuousLinearMap.comp_apply,hd]
  · rw [Connection.ddc_congr hr, Connection.ddc_pullback hj hf',thetaEntry,thetaEntry]
    have he : fderiv ℝ j w ∘ ![L.symm v,Complex.I • L.symm v] =
        ![((0 : ℂ),v), Complex.I • ((0 : ℂ),v)] := by
      funext i
      fin_cases i
      · exact hd v
      · change fderiv ℝ j w (Complex.I • L.symm v) = Complex.I • ((0 : ℂ),v)
        rw [← map_smul,hd]
        simp
    exact congrArg (fun u => (Connection.ddc f (s,φ w) u).re) he

private theorem leviVariation {P : Type} [TopologicalSpace P] {a : P}
    {g : P → H 2 →L[ℝ] ℝ} {L : P → Piece (H 2) 2} {f : ℂ × H 2 → ℝ}
    {q : P → ℂ × H 2} (hq : ContinuousAt q a) (hf : ContDiffAt ℝ 2 f (q a))
    (h : ∀ᶠ p in 𝓝 a, ∃ A : H 2 ≃ₗ[ℂ] H 2, ∀ v : H 2,
      g p (A v) = fderiv ℝ f (q p) (0,v) ∧
      thetaEntry (L p) (A v) = thetaEntry (Connection.ddc f (q p)) (0,v)) :
    ContinuousLeviData a g L := by
  classical
  obtain ⟨V,hV,hV'⟩ := eventually_iff_exists_mem.mp h
  choose A₀ hB using hV'
  let A (p : P) := if hp : p ∈ V then A₀ p hp else LinearEquiv.refl ℂ (H 2)
  refine ⟨fun p => (A p).restrictScalars ℝ, fun v => ?_⟩
  have hq' : ContinuousAt (fun u : P × H 2 => q u.1) (a,v) := hq.comp continuousAt_fst
  have hv : ContinuousAt (fun u : P × H 2 => ((0 : ℂ),u.2)) (a,v) :=
    continuousAt_const.prodMk_nhds continuousAt_snd
  have hi : ContinuousAt (fun u : P × H 2 => ((0 : ℂ),Complex.I • u.2)) (a,v) :=
    by fun_prop
  have h₁ := hf.fderiv_right (m := 1) le_rfl
  have h₂ := (h₁.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun u : P × H 2 => q u.1) hq'
  have hd := h₁.continuousAt.comp (f := fun u : P × H 2 => q u.1) hq'
  have hh : ∀ᶠ u : P × H 2 in 𝓝 (a,v), ∀ w : H 2,
      g u.1 (A u.1 w) = fderiv ℝ f (q u.1) (0,w) ∧
      thetaEntry (L u.1) (A u.1 w) = thetaEntry (Connection.ddc f (q u.1)) (0,w) := by
    filter_upwards [continuousAt_fst (p := (a,v)) hV] with u hu
    dsimp only [A]
    change u.1 ∈ V at hu
    rw [dite_eq_left hu]
    exact hB u.1 hu
  refine ⟨(hd.clm_apply hv).congr_of_eventuallyEq ?_,
    (hd.clm_apply hi).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hh] with u hu
    exact (hu _).1
  · filter_upwards [hh] with u hu
    exact (congrArg (g u.1) (map_smul (A u.1) Complex.I u.2).symm).trans (hu _).1
  · apply ((((h₂.clm_apply hi).clm_apply hi).add
      ((h₂.clm_apply hv).clm_apply hv)).div_const (4 * Real.pi)).congr_of_eventuallyEq
    filter_upwards [hh,hq'.eventually (hf.eventually (by simp))] with u hu hfu
    refine (hu u.2).2.trans ?_
    change ContDiffAt ℝ 2 f (q u.1) at hfu
    simp only [thetaEntry,ddc_eval hfu,Complex.ofReal_re,smul_smul,Complex.I_mul_I,
      neg_one_smul,map_neg,sub_neg_eq_add,Function.comp_apply]
    simp only [Prod.smul_mk,smul_zero,Pi.add_apply]

private theorem chartDerivative {φ : H 2 → H 2} {a : H 2}
    (ha : AnalyticAt ℂ φ a)
    (h : ∃ χ : H 2 → H 2, AnalyticAt ℂ χ (φ a) ∧ ∀ᶠ w in 𝓝 a, χ (φ w) = w) :
    Function.Bijective (fderiv ℂ φ a) := by
  obtain ⟨χ,hχ,hχφ⟩ := h
  have he : χ ∘ φ =ᶠ[𝓝 a] id := hχφ
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp a hχ.differentiableAt ha.differentiableAt,fderiv_id] at hd
  have hi : Function.Injective (fderiv ℂ φ a) := by
    intro v w hvw
    have h' : (fderiv ℂ χ (φ a)).comp (fderiv ℂ φ a) v =
        (fderiv ℂ χ (φ a)).comp (fderiv ℂ φ a) w := by
      simp only [ContinuousLinearMap.comp_apply,hvw]
    rwa [hd] at h'
  have hs : Function.Surjective (fderiv ℂ φ a).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hi
  exact ⟨hi,hs⟩

/-- Local coordinates for the smooth identifications in v7, lines 929–937.
In a submersion chart over the annulus, `q` records the moving point
and `G` is the inverse transport to the reference fiber. The fiber
coordinate `φ` in this chart is written in the preferred local chart at
each moving point. The map `χ` is its local holomorphic inverse.
The preferred charts need not vary continuously. -/
def MovingCoordinates
    (T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y))
    (U : Set (F z)) : Prop :=
  ∀ x ∈ closure U, ∃ (q : Circle × F z → ℂ × H 2) (G : ℂ × H 2 → F z),
    ContinuousAt q (z,x) ∧ G (q (z,x)) = x ∧
    (∀ᶠ w in 𝓝 (q (z,x)), ContMDiffAt 𝓘(ℝ,ℂ × H 2) 𝓘(ℝ,H 2) ∞ G w) ∧
    ∀ᶠ p in 𝓝 (z,x), p.2 ∈ (T p.1).source ∧ ∃ φ : H 2 → H 2,
      let u := T p.1 p.2
      let c := chartAt (H 2) u
      q p = ((p.1 : ℂ),φ (c u)) ∧ AnalyticAt ℂ φ (c u) ∧
        (∃ χ : H 2 → H 2, AnalyticAt ℂ χ (φ (c u)) ∧ ∀ᶠ w in 𝓝 (c u), χ (φ w) = w) ∧
        ∀ᶠ w in 𝓝 (c u), (T p.1).symm (c.symm w) = G ((p.1 : ℂ),φ w)

/-- A smooth motion gives the continuous first and Levi derivatives
of every transported defining function. -/
theorem MovingCoordinates.movingLevi
    {T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y)}
    {U : Set (F z)} (h : MovingCoordinates T U) : MovingLevi T U := by
  intro x hx R hR
  obtain ⟨q,G,hq,hx',hG,hg⟩ := h x (frontier_subset_closure hx)
  have hs : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ R (G (q (z,x))) := by
    rw [hx',contMDiffAt_iff]
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,range_id,
      contDiffWithinAt_univ]
    have hr := hR.self_of_nhds
    refine ⟨?_,hr⟩
    let e := chartAt (H 2) x
    have hm : x ∈ e.source := mem_chart_source _ _
    refine (hr.continuousAt.comp (e.continuousAt hm)).congr ?_
    filter_upwards [e.open_source.eventually_mem hm] with y hy
    exact congrArg R (e.left_inv hy)
  have hf : ContDiffAt ℝ 2 (R ∘ G) (q (z,x)) :=
    (contMDiffAt_iff_contDiffAt.mp (hs.comp _ hG.self_of_nhds)).of_le (by simp)
  apply leviVariation hq hf
  filter_upwards [hg,hq.eventually (hf.eventually (by simp))] with p hp hfp
  obtain ⟨φ,hφ,ha,hb,he⟩ := hp.2
  rw [hφ] at hfp ⊢
  apply sliceEntries ha (chartDerivative ha hb) hfp
  filter_upwards [he] with y hy
  exact congrArg R hy

private theorem smoothInverseChart {y : Circle} {a : F y} {G : ℂ × H 2 → F z}
    {φ : H 2 → H 2} {f : F y → F z}
    (hG : ContMDiffAt 𝓘(ℝ,ℂ × H 2) 𝓘(ℝ,H 2) ∞ G ((y : ℂ),φ (chartAt (H 2) a a)))
    (ha : AnalyticAt ℂ φ (chartAt (H 2) a a))
    (he : ∀ᶠ w in 𝓝 (chartAt (H 2) a a), f ((chartAt (H 2) a).symm w) = G ((y : ℂ),φ w)) :
    ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ f a := by
  let c := chartAt (H 2) a
  let j := fun w => ((y : ℂ),φ w)
  have hj : AnalyticAt ℂ j (c a) := analyticAt_const.prod ha
  have hs : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ c a := by
    rw [contMDiffAt_iff]
    refine ⟨c.continuousAt (mem_chart_source _ _),?_⟩
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,range_id,
      contDiffWithinAt_univ]
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ _))] with w hw
    exact c.right_inv hw
  have hp : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (G ∘ j) (c a) :=
    hG.comp (f := j) (c a) (contMDiffAt_iff_contDiffAt.mpr hj.restrictScalars.contDiffAt)
  apply (hp.comp a hs).congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.eventually he,
    c.open_source.eventually_mem (mem_chart_source _ _)] with x hx hc
  exact (congrArg f (c.left_inv hc)).symm.trans hx

private theorem smoothNearby
    {T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y)}
    {U : Set (F z)} (h : MovingCoordinates T U) (hk : IsCompact (closure U)) :
    ∀ᶠ y in 𝓝 z, closure U ⊆ (T y).source ∩ interior {x |
      ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (T y).symm (T y x)} := by
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨q,G,hq,-,hG,hg⟩ := h x hx
  have hh : ∀ᶠ p : Circle × F z in 𝓝 (z,x),
      ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (T p.1).symm (T p.1 p.2) := by
    filter_upwards [hq.eventually hG,hg] with p hp hp'
    obtain ⟨φ,hφ,ha,-,he⟩ := hp'.2
    rw [hφ] at hp
    exact smoothInverseChart hp ha he
  filter_upwards [hg,hh.eventually_nhds] with p hp hp'
  refine ⟨hp.1,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hc : ContinuousAt (fun s : F z => (p.1,s)) p.2 := continuousAt_const.prodMk_nhds continuousAt_id
  exact hc.eventually hp'

/-- The family of closed tubes before the restriction to their interiors
in lines 845–868. The squared norm of the canonical section is given
in local frames, and the compact union of outer boundaries is
disjoint from its zero set. -/
structure ClosedTubes (F : Circle → Type) [∀ z, TopologicalSpace (F z)]
    (K : Type) [TopologicalSpace K] where
  proj : K → Circle
  compact : ∀ z, IsCompact (proj ⁻¹' {z})
  incl : ∀ z, F z → K
  embedding : ∀ z, Topology.IsEmbedding (incl z)
  proj_incl : ∀ z x, proj (incl z x) = z
  outer : IsCompact {x | x ∉ range (incl (proj x))}
  normSq : K → ℝ
  frame : ∀ x, ∃ (w : K → ℂ) (φ : K → ℝ), ContinuousAt w x ∧ ContinuousAt φ x ∧
    ∀ᶠ u in 𝓝 x, normSq u = ‖w u‖ ^ 2 * Real.exp (-φ u)
  disjoint : ∀ x, x ∉ range (incl (proj x)) → normSq x ≠ 0

variable {K : Type} [TopologicalSpace K]

namespace ClosedTubes
omit [∀ z, ChartedSpace (H 2) (F z)]

variable (D : ClosedTubes F K)

theorem continuous_normSq : Continuous D.normSq := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨w,φ,hw,hφ,he⟩ := D.frame x
  exact ((hw.norm.pow 2).mul hφ.neg.rexp).congr_of_eventuallyEq he

theorem nonneg_normSq (x : K) : 0 ≤ D.normSq x := by
  obtain ⟨w,φ,-,-,he⟩ := D.frame x
  rw [he.self_of_nhds]
  positivity

/-- One constant works simultaneously on all outer boundaries. -/
theorem rescale : ∃ c : ℝ, 0 < c ∧ ∀ x, x ∉ range (D.incl (D.proj x)) → 1 < c * D.normSq x := by
  by_cases h : {x | x ∉ range (D.incl (D.proj x))}.Nonempty
  · obtain ⟨x,hx,hmin⟩ := D.outer.exists_isMinOn h D.continuous_normSq.continuousOn
    have hm := (D.nonneg_normSq x).lt_of_ne (D.disjoint x hx).symm
    refine ⟨2 / D.normSq x,by positivity,fun y hy => ?_⟩
    calc
      1 < 2 / D.normSq x * D.normSq x := by rw [div_mul_cancel₀ _ hm.ne']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin hy) (by positivity)
  · exact ⟨1,one_pos,fun x hx => False.elim (h ⟨x,hx⟩)⟩

/-- The restriction of the rescaled squared norm to a tube interior. -/
def radius (z : Circle) (x : F z) := D.rescale.choose * D.normSq (D.incl z x)

/-- The zero set of the original squared norm in one fiber. -/
def curve (z : Circle) := {x | D.normSq (D.incl z x) = 0}

theorem zero_set (z : Circle) : {x | D.radius z x = 0} = D.curve z := by
  ext x
  simp only [mem_ofPred_eq,curve,radius,mul_eq_zero,D.rescale.choose_spec.1.ne',false_or]

theorem continuous_radius (z : Circle) : Continuous (D.radius z) :=
  continuous_const.mul (D.continuous_normSq.comp (D.embedding z).continuous)

theorem nonneg_radius (z : Circle) (x : F z) : 0 ≤ D.radius z x :=
  mul_nonneg D.rescale.choose_spec.1.le (D.nonneg_normSq _)

theorem compact_radius (z : Circle) : IsCompact {x | D.radius z x ≤ 1} := by
  have he : D.incl z '' {x | D.radius z x ≤ 1} =
      D.proj ⁻¹' {z} ∩ {u | D.rescale.choose * D.normSq u ≤ 1} := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨D.proj_incl z x,hx⟩
    · rintro ⟨hu,hx⟩
      change D.proj u = z at hu
      have hr : u ∈ range (D.incl (D.proj u)) := by
        by_contra ho
        exact (D.rescale.choose_spec.2 u ho).not_ge hx
      rw [hu] at hr
      obtain ⟨x,rfl⟩ := hr
      exact ⟨x,hx,rfl⟩
  rw [(D.embedding z).isCompact_iff,he]
  exact (D.compact z).inter_right (isClosed_le (continuous_const.mul D.continuous_normSq)
    continuous_const)

end ClosedTubes

/-- Local smooth identifications preserving the curves, before taking
derivatives of any defining function. -/
def JointTransport (D : ClosedTubes F K) : Prop :=
  ∀ z U, Candidate (D.radius z) StrongBoundary U →
    ∃ T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y),
      T z = OpenPartialHomeomorph.refl (F z) ∧ MovingCoordinates T U ∧
      (∀ x ∈ closure U, ContinuousAt (fun p : Circle × F z => D.incl p.1 (T p.1 p.2)) (z,x)) ∧
      ∀ᶠ y in 𝓝 z, T y '' D.curve z = D.curve y

/-- Shrink the domains of the partial identifications around the compact
closure, using the smooth local inverse on the total space. -/
theorem JointTransport.smoothFiberCharts {D : ClosedTubes F K}
    (h : JointTransport D) : SmoothFiberCharts D.radius := by
  classical
  intro z U hU
  obtain ⟨T,hid,hm,hc,hY⟩ := h z U hU
  let W (y : Circle) := interior {x | ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (T y).symm (T y x)}
  let E (y : Circle) := if y = z then T y else (T y).restrOpen (W y) isOpen_interior
  have hE (y : Circle) : ⇑(E y) = ⇑(T y) := by
    dsimp only [E]
    split <;> rfl
  have hE' (y : Circle) : ⇑(E y).symm = ⇑(T y).symm := by
    dsimp only [E]
    split <;> rfl
  have he : E z = OpenPartialHomeomorph.refl (F z) := by simp [E,hid]
  refine ⟨E,he,?_,?_,?_⟩
  · intro x hx
    simp only [hE]
    exact continuousAt_const.mul (D.continuous_normSq.continuousAt.comp (hc x hx))
  · unfold MovingLevi
    simp only [hE,hE']
    exact hm.movingLevi
  · filter_upwards [smoothNearby hm hU.compact,hY] with y hy hy'
    refine ⟨?_,?_,by rw [hE,D.zero_set,D.zero_set]; exact hy'⟩
    · by_cases h : y = z
      · subst y
        rw [he]
        exact subset_univ _
      · simpa only [E,ite_eq_right h,OpenPartialHomeomorph.restrOpen_source] using hy
    · by_cases h : y = z
      · subst y
        rw [he]
        exact contMDiffOn_id
      · intro w hw
        have hsw := (E y).map_target hw
        have hi : (E y).symm w ∈ W y := by
          have heq : (E y).source = (T y).source ∩ W y := by
            simp only [E,ite_eq_right h,OpenPartialHomeomorph.restrOpen_source]
          rw [heq] at hsw
          exact hsw.2
        have hd : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,H 2) ∞ (T y).symm (T y ((E y).symm w)) :=
          interior_subset hi
        rw [← hE,← hE',(E y).right_inv hw] at hd
        exact hd.contMDiffWithinAt

/-- Theorem 1.2 using smooth tubular coordinates and the local smooth
identifications over the annulus in both parts of Lemma 3.1. -/
theorem theorem_1_2_of_joint_transport [∀ z, T2Space (F z)]
    (D : ClosedTubes F K) (finiteType flat : Circle → Prop)
    (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)
    (ht : JointTransport D)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → SmoothTubularPotential (D.radius z))
    (hInfinite : ∀ z, ¬ RootParameter z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ {x | D.radius z x = 0} ⊆ V ∧
      ∀ U, Candidate (D.radius z) StrongBoundary U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (D.radius z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ClassGamma finiteType flat z ∧
      HasBasis (D.radius z) StrongBoundary ∧ BoundedPSH (D.radius z) (pshOn z)} := by
  exact theorem_1_2_of_tubular_potential D.radius finiteType flat pshOn
    D.continuous_radius D.nonneg_radius D.compact_radius ht.smoothFiberCharts hFinite
    (fun z hz => (hUeda z hz).toTubularPotential) hInfinite hFlat hKOiii hKO

end DivisorNeighborhoods.Gamma
