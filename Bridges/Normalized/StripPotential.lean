module

public import Bridges.Normalized.TubeNormal

/-!
# Local potentials on the tubes in §3

Use lifts of the elliptic coordinate and the smooth transverse coordinate
of the closed tubes, before the rescaling of the disc by 32.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600
attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

namespace StripPotential
variable {z : Circle}

def region (z : Circle) (i : Total) : Set (Fiber z) :=
  inclusion.total z ⁻¹' (patch i).V

def base (z : Circle) (i : Total) (x : Fiber z) := (patch i).lift (inclusion.total z x)

def transverse (z : Circle) (i : Total) (x : Fiber z) := (patch i).trans (inclusion.total z x)

def rho (z : Circle) (x : Fiber z) : ℝ := (radius (inclusion.total z x) / 32) ^ 2

def potential (z : Circle) (i : Total) (x : Fiber z) : ℝ :=
  ‖base z i x‖ ^ 2 + rho z x

theorem opened (z : Circle) (i : Total) : IsOpen (region z i) :=
  (patch i).opened.preimage (inclusion.embedding.comp (tubes.embedding z)).continuous

theorem covers (z : Circle) : tubes.curve z ⊆ ⋃ i, region z i := by
  intro x _
  exact mem_iUnion.mpr ⟨inclusion.total z x,cover _⟩

variable {i j : Total} {x : Fiber z}

theorem equation (h : x ∈ region z i) :
    x ∈ tubes.curve z ↔ transverse z i x = 0 :=
  (inclusion.zero (tubes.incl z x)).symm.trans ((patch i).locus h)

theorem local_radius (h : x ∈ region z i) :
    ∀ᶠ y in 𝓝 x, rho z y = ‖normal (base z i y) (unitParam z) (transverse z i y)‖ ^ 2 := by
  filter_upwards [(opened z i).eventually_mem h] with u hu
  let y := inclusion.total z u
  have hy : y ∈ (sheet i).source := hu
  have hs : ((sheet i y).1.2 : ℂ) = z := by
    have hz : charts.projection y = z := (projection_eq y).trans
      (congrArg Subtype.val (foot_param.mp u.property.1))
    rw [SuspensionCharts.projection,charts.base_eq (i := i) hy] at hz
    exact hz
  change (radius y / 32) ^ 2 = ‖normal ((patch i).lift y) (z : ℂ) (sheet i y).2‖ ^ 2
  rw [radius_sheet hy,patch_lift hy,chartCoord,hs]
  ring

private theorem shift_eq {X : Type} [TopologicalSpace X] {p : X} {a b : X → ℂ}
    (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (h : ∀ᶠ x in 𝓝 p, squareProjection (a x) = squareProjection (b x)) :
    ∃ c : ℂ, ∀ᶠ x in 𝓝 p, a x = b x + c := by
  let c := a p - b p
  have hc : squareProjection c = 0 := by
    unfold c
    rw [map_sub,h.self_of_nhds,sub_self]
  obtain ⟨e,he,heq⟩ := square_cover (a p)
  have hc' : b p + c ∈ e.source := by
    rw [show b p + c = a p by unfold c; abel]
    exact he
  refine ⟨c,?_⟩
  filter_upwards [h,ha.eventually (e.open_source.eventually_mem he),
    (hb.add (continuousAt_const (y := c))).eventually (e.open_source.eventually_mem hc')]
    with x hx hm hn
  apply e.injOn hm hn
  change e (a x) = e (b x + c)
  rw [← heq,map_add,hx,hc,add_zero]

theorem displacement (h : x ∈ region z i) (h' : x ∈ region z j)
    (ha : ContinuousAt (base z i) x) (hb : ContinuousAt (base z j) x) :
    ∃ c : ℂ, ∀ᶠ y in 𝓝 x, base z i y = base z j y + c := by
  apply shift_eq ha hb
  filter_upwards [(opened z i).eventually_mem h,(opened z j).eventually_mem h'] with y hy hy'
  exact ((patch i).proj hy).trans ((patch j).proj hy').symm

local notation "I" => 𝓘(ℂ,H 2)
local notation "P" => 𝓘(ℂ,ℂ × ℂ)

private theorem inj_pair {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    {x : X} {f : X → ℂ × ℂ} {g : ℂ × ℂ → X} (hf : ContMDiffAt I P ∞ f x)
    (hg : ContMDiffAt P I ∞ g (f x)) (he : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv I P f x) := by
  have hc := mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at hc
  intro v w h
  have h' := congrArg (mfderiv P I g (f x)) h
  apply (tangentSpaceCast I (id x) ((g ∘ f) x)).injective
  exact (DFunLike.congr_fun hc v).trans (h'.trans (DFunLike.congr_fun hc w).symm)

variable {A : Atlas (Fiber z)} {k : A.Pure 2}
    (hw : A.Regular charts.atlas (inclusion.total z))
    (hi : Immersive k charts.pure (inclusion.total z))

include hw hi in
theorem coordinates (h : x ∈ region z i) :
    letI := k.charted
    let f := fun y => (base z i y, transverse z i y)
    ContMDiffAt I 𝓘(ℂ) ∞ (base z i) x ∧ ContMDiffAt I 𝓘(ℂ) ∞ (transverse z i) x ∧
      Function.Injective (mfderiv I P f x) := by
  let := k.charted
  let := k.complex ∞
  let f := fun y => (base z i y, transverse z i y)
  have hr : range (inclusion.total z) = domain ∩ charts.projection ⁻¹' {(z : ℂ)} := by
    rw [parameter_level]
    exact interiors z
  obtain ⟨e,hs,he,hh,hb⟩ := MarkedFiber.lift_chart charts inclusion open_domain hr hw hi
    (patch i).sheet (patch i).a (patch i).shift.val (region z i) (opened z i)
    (fun y hy => ⟨((patch i).sub _ hy).1,((patch i).sub _ hy).2.2⟩)
  have hx : x ∈ e.source := hs.symm ▸ h
  have hm : e =ᶠ[𝓝 x] f := by
    filter_upwards [(opened z i).eventually_mem h] with y hy
    exact he y hy
  have hf : ContMDiffAt I P ∞ f x :=
    ((hh.contMDiffAt (e.open_source.mem_nhds hx)).comp x
      (SurfaceModel.toPair x)).congr_of_eventuallyEq hm.symm
  have hg : ContMDiffAt P I ∞ e.symm (f x) := by
    rw [← hm.self_of_nhds]
    exact (SurfaceModel.ofPair _).comp _ (hb.contMDiffAt (e.open_target.mem_nhds (e.map_source hx)))
  refine ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp x hf,
    (ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp x hf,
    inj_pair hf hg ?_⟩
  filter_upwards [hm,e.open_source.eventually_mem hx] with y hy hy'
  exact (congrArg e.symm hy.symm).trans (e.left_inv hy')

end StripPotential
end DivisorNeighborhoods.Gamma.Family.Tubes
