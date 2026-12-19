module

public import Bridges.GammaProductV7
public import ANNS.ChapterIII.RetractionImage
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The suspension charts in §3 of v7

The input is the local topological gluing in the cited suspension construction.
We descend the complex structure and recover the product divisor and the
parameter submersion from the same charts.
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

open Projection

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}

/-- The transverse coordinate change on a suspension overlap. On a
backwards crossing the inverse branch is specified by its equation. -/
def SuspensionChange (u : (Square × S) × ℂ → ℂ) (p : (Square × S) × ℂ) : Prop :=
  (u =ᶠ[𝓝 p] Prod.snd) ∨
  (∀ᶠ z in 𝓝 p, u z = (z.1.2 : ℂ) * z.2 + z.2 ^ 2) ∨
  (∀ᶠ z in 𝓝 p, z.2 = (z.1.2 : ℂ) * u z + u z ^ 2)

/-- Topological data from the suspension in lines 827–832. Base
coordinates are already taken modulo the periods of E. The last two
conditions say precisely that the zero sections cover and are glued. -/
structure SuspensionCharts (X : Type) [TopologicalSpace X] (S : TopologicalSpace.Opens ℂ) where
  sheet : X → OpenPartialHomeomorph X ((Square × S) × ℂ)
  cover : ∀ i, i ∈ (sheet i).source
  agree : ∀ i j, ∀ x ∈ (sheet i).source ∩ (sheet j).source, (sheet i x).1 = (sheet j x).1
  normal : ∀ i j, ∀ x ∈ (sheet i).source ∩ (sheet j).source,
    SuspensionChange (fun z => (sheet j ((sheet i).symm z)).2) (sheet i x)
  zero_cover : ∀ p : Square × S, ∃ i, (p,0) ∈ (sheet i).target
  zero_glue : ∀ p : Square × S, ∀ i j, (p,0) ∈ (sheet i).target → (p,0) ∈ (sheet j).target →
    (sheet i).symm (p,0) = (sheet j).symm (p,0)

namespace SuspensionCharts

abbrev model (S : TopologicalSpace.Opens ℂ) := (curveFamily S).prod Atlas.line

/-- A reverse crossing cannot meet the critical point of the polynomial.
Indeed the two nearby points with transverse coordinates w ± d would
otherwise have the same image under the inverse homeomorphism. -/
private theorem noncritical {a : OpenPartialHomeomorph ((Square × S) × ℂ) ((Square × S) × ℂ)}
    {p : (Square × S) × ℂ} (hp : p ∈ a.source)
    (hb : ∀ᶠ z in 𝓝 p, (a z).1 = z.1)
    (he : ∀ᶠ z in 𝓝 p, z.2 = (z.1.2 : ℂ) * (a z).2 + (a z).2 ^ 2) :
    (p.1.2 : ℂ) + 2 * (a p).2 ≠ 0 := by
  intro hn
  let w := (a p).2
  let g : ℂ → (Square × S) × ℂ := fun d => (p.1,w + d)
  have hg : ContinuousAt g 0 := continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
  have hg0 : g 0 = a p := by
    simp only [g,add_zero,← hb.self_of_nhds,w]
  have ht : Tendsto g (𝓝 0) (𝓝 (a p)) := hg0 ▸ hg
  have h : ∀ᶠ d in 𝓝 (0 : ℂ),
      a.symm (g d) = (p.1, (p.1.2 : ℂ) * (w + d) + (w + d)^2) ∧ g d ∈ a.target := by
    filter_upwards [ht.eventually (a.open_target.eventually_mem (a.map_source hp)),
      ht.eventually ((a.tendsto_symm hp).eventually (hb.and he))] with d hd hh
    have hf := hh.1
    have hs := hh.2
    rw [a.right_inv hd] at hf hs
    refine ⟨Prod.ext hf.symm ?_,hd⟩
    rw [hs,← hf]
  have hneg : ∀ᶠ d in 𝓝 (0 : ℂ), a.symm (g (-d)) =
      (p.1, (p.1.2 : ℂ) * (w + -d) + (w + -d)^2) ∧ g (-d) ∈ a.target := by
    have ht' : Tendsto Neg.neg (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    exact ht'.eventually h
  obtain ⟨d,⟨hd,hnd⟩,hd0⟩ :=
    ((h.and hneg).filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)) |>.and
      self_mem_nhdsWithin).exists
  have heq : a.symm (g d) = a.symm (g (-d)) := by
    rw [hd.1,hnd.1]
    refine Prod.ext rfl ?_
    dsimp only
    change (p.1.2 : ℂ) + 2 * w = 0 at hn
    linear_combination 2 * d * hn
  have hwd : w + d = w + -d := congrArg Prod.snd (a.symm.injOn hd.2 hnd.2 heq)
  apply hd0
  show d = 0
  linear_combination hwd / 2

/-- The inverse crossing is holomorphic jointly in the parameter and
the transverse variable. Complete the square, then use the local
analytic inverse of squaring at the given nonzero branch. -/
theorem regular_normal {a : OpenPartialHomeomorph ((Square × S) × ℂ) ((Square × S) × ℂ)}
    {p : (Square × S) × ℂ} (hp : p ∈ a.source)
    (hb : ∀ᶠ z in 𝓝 p, (a z).1 = z.1)
    (h : SuspensionChange (fun z => (a z).2) p) : (model S).Good (fun z => (a z).2) p := by
  let u := fun z => (a z).2
  have hc : ContinuousAt u p := (a.continuousAt hp).snd
  let t : (Square × S) × ℂ → ℂ := fun z => z.1.2
  let w : (Square × S) × ℂ → ℂ := Prod.snd
  have ht : (model S).Good t p := Atlas.line_iff.mp <|
    (Atlas.to_open_iff S (Prod.snd ∘ Prod.fst)).mp <|
      (Atlas.snd squareAtlas (Atlas.line.openAtlas S) p.1).comp
        (Atlas.fst (curveFamily S) Atlas.line p)
  have hw : (model S).Good w p := Atlas.line_iff.mp (Atlas.snd (curveFamily S) Atlas.line p)
  rcases h with he|he|he
  · exact hw.congr he.symm
  · have hg : (model S).Good (fun z => t z * w z + w z ^ 2) p :=
      AnalyticAt.add (AnalyticAt.mul ht hw) (AnalyticAt.pow hw 2)
    exact hg.congr (he.mono fun _ hz => hz.symm)
  have hn := noncritical hp hb he
  let v := fun z => t z + 2 * u z
  have hv : ContinuousAt v p := ht.continuousAt.add (continuousAt_const.mul hc)
  let q : ℂ → ℂ := fun a => a ^ 2
  have hs : (model S).Good (q ∘ v) p := by
    have hg : (model S).Good (fun z => t z ^ 2 + 4 * w z) p :=
      AnalyticAt.add (AnalyticAt.pow ht 2) (AnalyticAt.mul analyticAt_const hw)
    apply hg.congr
    filter_upwards [he] with z hz
    change (z.1.2 : ℂ) ^ 2 + 4 * z.2 = ((z.1.2 : ℂ) + 2 * u z) ^ 2
    rw [hz]
    ring
  have hq : AnalyticAt ℂ q (v p) := analyticAt_id.pow 2
  have hd : deriv q (v p) ≠ 0 := by
    rw [(hasDerivAt_pow 2 (v p)).deriv]
    simpa using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (show v p ≠ 0 from hn)
  have hg : (model S).Good v p := by
    have hi := Atlas.line_good.mpr (hq.analyticAt_localInverse hd)
    apply (hi.comp (F := q ∘ v) (Atlas.line_iff.mpr hs)).congr
    exact hv.eventually (hq.hasStrictDerivAt.eventually_left_inverse hd)
  have hu : (model S).Good (fun z => (v z - t z) * (2 : ℂ)⁻¹) p :=
    AnalyticAt.mul (AnalyticAt.sub hg ht) analyticAt_const
  apply hu.congr
  exact Eventually.of_forall fun z => by dsimp [v]; ring

variable (D : SuspensionCharts X S)

theorem compatible (i j : X) : Atlas.Descent.Compatible (model S) (D.sheet i) (D.sheet j) := by
  intro x hx
  let a := D.sheet i
  let b := D.sheet j
  have hm : (a.symm) (a x) ∈ b.source := by rw [a.left_inv hx.1]; exact hx.2
  have hc := a.symm.continuousAt (a.map_source hx.1)
  let c := a.symm.trans b
  have he : Prod.fst =ᶠ[𝓝 (a x)] Prod.fst ∘ c := by
    filter_upwards [a.open_target.eventually_mem (a.map_source hx.1),
      hc.eventually (b.open_source.eventually_mem hm)] with z hz hz'
    exact (congrArg Prod.fst (a.right_inv hz)).symm.trans
      (D.agree i j (a.symm z) ⟨a.map_target hz,hz'⟩)
  have hp : a x ∈ c.source := ⟨a.map_source hx.1,hm⟩
  exact Atlas.prod_iff.mpr ⟨(Atlas.fst (curveFamily S) Atlas.line (a x)).congr he,
    Atlas.line_iff.mpr (regular_normal (a := c) hp he.symm (D.normal i j x hx))⟩

def atlas : Atlas X := Atlas.Descent.atlas (model S) D.sheet D.cover D.compatible

theorem pure : D.atlas.Pure 3 :=
  fun x => Atlas.prod_pure (Atlas.prod_pure square_pure (Atlas.open_pure Atlas.line_pure S))
    Atlas.line_pure (D.sheet x x)

theorem forward {i x : X} (hx : x ∈ (D.sheet i).source) :
    D.atlas.RegularAt (model S) (D.sheet i) x :=
  Atlas.Descent.forward _ D.sheet D.cover D.compatible (fun j => D.compatible j i) hx

theorem backward {i : X} {z : (Square × S) × ℂ} (hz : z ∈ (D.sheet i).target) :
    (model S).RegularAt D.atlas (D.sheet i).symm z := by
  have h := Atlas.Descent.backward _ D.sheet D.cover D.compatible (D.compatible i)
    ((D.sheet i).map_target hz)
  rwa [(D.sheet i).right_inv hz] at h

/-- Elliptic coordinate together with the parameter. -/
def base (x : X) : Square × S := (D.sheet x x).1

theorem base_eq {i x : X} (hx : x ∈ (D.sheet i).source) :
    D.base x = (D.sheet i x).1 := D.agree x i x ⟨D.cover x,hx⟩

theorem base_symm {i : X} {z : (Square × S) × ℂ} (hz : z ∈ (D.sheet i).target) :
    D.base ((D.sheet i).symm z) = z.1 := by
  rw [D.base_eq ((D.sheet i).map_target hz),(D.sheet i).right_inv hz]

theorem regular_base : D.atlas.Regular (curveFamily S) D.base := by
  intro x
  apply ((Atlas.fst (curveFamily S) Atlas.line _).comp (D.forward (D.cover x))).congr
  filter_upwards [(D.sheet x).open_source.eventually_mem (D.cover x)] with y hy
  exact (D.base_eq hy).symm

def projection (x : X) : ℂ := (D.base x).2

theorem good_projection (x : X) : D.atlas.Good D.projection x :=
  Atlas.line_iff.mp <| (Atlas.to_open_iff S (Prod.snd ∘ D.base)).mp <|
    (Atlas.snd squareAtlas (Atlas.line.openAtlas S) _).comp (D.regular_base x)

def zero (p : Square × S) : X := (D.sheet (D.zero_cover p).choose).symm (p,0)

theorem zero_eq {p : Square × S} {i : X} (hp : (p,0) ∈ (D.sheet i).target) :
    D.zero p = (D.sheet i).symm (p,0) :=
  D.zero_glue p _ i (D.zero_cover p).choose_spec hp

theorem base_zero (p : Square × S) : D.base (D.zero p) = p :=
  D.base_symm (D.zero_cover p).choose_spec

theorem regular_zero : (curveFamily S).Regular D.atlas D.zero := by
  intro p
  obtain ⟨i,hi⟩ := D.zero_cover p
  let r : Square × S → (Square × S) × ℂ := fun z => (z,0)
  have hr : (curveFamily S).RegularAt (model S) r p :=
    (Atlas.identity (curveFamily S) p).pair (Atlas.line_iff.mpr (Atlas.good_const 0))
  apply ((D.backward hi).comp (F := r) hr).congr
  filter_upwards [hr.1.eventually ((D.sheet i).open_target.eventually_mem hi)] with q hq
  exact (D.zero_eq hq).symm

/-- ANNS III.2.44 applied to the projection onto E × S and its zero section. -/
theorem embedding [T2Space X] : (curveFamily S).ProperEmbedding D.atlas D.zero :=
  AnalyticGeometry.SmoothLocus.section_embedding D.regular_zero D.regular_base D.base_zero

theorem smooth [T2Space X] : IsSubmanifold D.atlas (range D.zero) := D.embedding.image

def product [T2Space X] : D.smooth.atlas.Biholo (curveFamily S) := D.embedding.biholo.symm

theorem projection_product [T2Space X] (y : range D.zero) :
    D.projection y = ((D.product.e y).2 : ℂ) := by
  have he : D.zero (D.product.e y) = y.val :=
    congrArg Subtype.val (D.embedding.biholo.e.apply_symm_apply y)
  unfold projection
  rw [← he,D.base_zero]

/-- In the suspension coordinates fix the elliptic and transverse
coordinates and vary only the parameter. This works off the divisor too. -/
theorem submersive : Submersive D.pure D.projection := by
  intro x hn
  let a := D.sheet x
  let p := a x
  let t : ℂ → S := fun z => if h : z ∈ S then ⟨z,h⟩ else p.1.2
  have hm : D.projection x ∈ S := p.1.2.property
  have hval : (Subtype.val ∘ t) =ᶠ[𝓝 (D.projection x)] id := by
    filter_upwards [S.isOpen.eventually_mem hm] with z hz
    change z ∈ S at hz
    simp only [Function.comp_apply,t,dite_eq_left hz,id_eq]
  have ht : Atlas.line.RegularAt (Atlas.line.openAtlas S) t (D.projection x) :=
    (Atlas.to_open_iff S t).mpr ((Atlas.identity Atlas.line _).congr hval.symm)
  have hp : Atlas.line.RegularAt squareAtlas (fun _ => p.1.1) (D.projection x) :=
    (Atlas.regularAt_iff (F := fun _ : ℂ => p.1.1) (squareAtlas.admits_chart _) (squareAtlas.mem p.1.1)).mpr
      ⟨continuousAt_const,fun _ => Atlas.good_const _⟩
  let s : ℂ → (Square × S) × ℂ := fun z => ((p.1.1,t z),p.2)
  have hs : Atlas.line.RegularAt (model S) s (D.projection x) :=
    (hp.pair ht).pair (Atlas.line_iff.mpr (Atlas.good_const p.2))
  have hsx : s (D.projection x) = p := by
    have e : t (D.projection x) = p.1.2 := Subtype.ext hval.eq_of_nhds
    simp only [s,e]
  have ha : s (D.projection x) ∈ a.target := hsx.symm ▸ a.map_source (D.cover x)
  let r := a.symm ∘ s
  have hr : r (D.projection x) = x := by
    rw [show r = a.symm ∘ s from rfl,Function.comp_apply,hsx]
    exact a.left_inv (D.cover x)
  have hc : Atlas.line.RegularAt D.atlas r (D.projection x) := (D.backward ha).comp hs
  let c := D.pure.coord x
  have hx : r (D.projection x) ∈ c.source := by rw [hr]; exact D.pure.mem x
  have hd : AnalyticAt ℂ (c ∘ r) (D.projection x) := by
    have hcoord := (Atlas.regularAt_iff (D.pure.admitted x) hx).mp hc
    exact (analyticAt_pi_iff (f := fun i z => c (r z) i)).mpr
      (fun i => Atlas.line_good.mp (hcoord.2 i))
  let f := D.projection ∘ c.symm
  have hg : DifferentiableAt ℂ f ((c ∘ r) (D.projection x)) := by
    rw [Function.comp_apply,hr]
    exact (show AnalyticAt ℂ f (c x) from
      (Atlas.good_iff (D.pure.admitted x) (D.pure.mem x)).mp (D.good_projection x)).differentiableAt
  have eq : f ∘ (c ∘ r) =ᶠ[𝓝 (D.projection x)] id := by
    filter_upwards [hc.1.eventually (c.open_source.eventually_mem hx),
      hs.1.eventually (a.open_target.eventually_mem ha),hval] with z hz hz' he
    simp only [f,Function.comp_apply,c.left_inv hz]
    change ((D.base ((D.sheet x).symm (s z))).2 : ℂ) = z
    rw [D.base_symm hz']
    exact he
  have hq := eq.fderiv_eq (𝕜 := ℂ)
  change fderiv ℂ f (c x) = 0 at hn
  rw [fderiv_comp _ hg hd.differentiableAt,Function.comp_apply,hr,hn,
    ContinuousLinearMap.zero_comp,fderiv_id] at hq
  exact zero_ne_one (congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hq)

end SuspensionCharts

variable [T2Space X] [SigmaCompactSpace X]
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- Theorem 1.2 from the topological suspension charts. The threefold,
its holomorphic submersion, and the smooth product divisor are all
constructed here. The tube and the later fiberwise inputs remain. -/
theorem theorem_1_2_of_gluing (D : SuspensionCharts X S)
    (M : TubeMap T (range D.zero)) (U : Set X) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)}) :
    ∃ W : ∀ z, Atlas (F z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular D.atlas (M.total z)) ∧
    (∀ z, Immersive (k z) D.pure (M.total z)) ∧
    letI := D.pure.charted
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
  exact theorem_1_2_of_product D.pure D.smooth D.good_projection D.submersive
    D.product D.projection_product M U ho he

end DivisorNeighborhoods.Gamma
