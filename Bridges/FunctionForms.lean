module

public import Bridges.Field
public import Bridges.Model

/-!
# Scalar forms, dᶜ and the Levi form in point frames

Smoothness is only required at points of the open punctured domain.
The transformation law for dᶜ uses complex linearity of the holomorphic
transition derivative.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Forms ANNS ANNS.ChartTangentMaps Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] [ChartedSpace (BoxFormStokes.Model n) X]
    {c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)}
    (C : OrientedAtlasIntegral.OrientedCover c)

open ANNS.BoxFormStokes
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {j : ℕ}

open Complex Connection
variable {f : M → ℝ} {w z : M}

section Coordinate
omit [FiniteDimensional ℝ E]

theorem SmoothAt.overlap (hf : SmoothAt E f w) (hz : w ∈ (chartAt E z).source) :
    ContDiffAt ℝ ∞ (localFn E f z) (chartAt E z w) := by
  let t := chartAt E w ∘ (chartAt E z).symm
  let y := chartAt E z w
  have hw := mem_chart_source E w
  have he : t y = chartAt E w w := by simp [t,y,(chartAt E z).left_inv hz]
  have h : AnalyticAt ℂ t y := Gluing.analytic_change hz hw
  have hs : ContDiffAt ℝ ∞ (localFn E f w) (t y) := he.symm ▸ hf
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  apply (hs.comp y (h.restrictScalars.contDiffAt)).congr_of_eventuallyEq
  have hn : ∀ᶠ u in 𝓝 y, (chartAt E z).symm u ∈ (chartAt E w).source := by
    apply ((chartAt E z).continuousAt_symm ((chartAt E z).map_source hz)).eventually
      (p := fun a => a ∈ (chartAt E w).source)
    rw [(chartAt E z).left_inv hz]
    exact (chartAt E w).open_source.mem_nhds hw
  filter_upwards [hn] with u hu
  simp [t,localFn,(chartAt E w).left_inv hu]

theorem SmoothAt.diff_change (hf : SmoothAt E f w) (hz : w ∈ (chartAt E z).source) :
    diff E f w = (fderiv ℝ (localFn E f z) (chartAt E z w)).comp (change E w z) := by
  let t := chartAt E z ∘ (chartAt E w).symm
  let y := chartAt E w w
  have hw := mem_chart_source E w
  have he : t y = chartAt E z w := by simp [t,y,(chartAt E w).left_inv hw]
  have h : AnalyticAt ℂ t y := Gluing.analytic_change hw hz
  have hs : ContDiffAt ℝ ∞ (localFn E f z) (t y) := he.symm ▸ hf.overlap hz
  have hn : ∀ᶠ u in 𝓝 y, (chartAt E w).symm u ∈ (chartAt E z).source := by
    apply ((chartAt E w).continuousAt_symm ((chartAt E w).map_source hw)).eventually
      (p := fun a => a ∈ (chartAt E z).source)
    rw [(chartAt E w).left_inv hw]
    exact (chartAt E z).open_source.mem_nhds hz
  have heq : localFn E f w =ᶠ[𝓝 y] localFn E f z ∘ t := by
    filter_upwards [hn] with u hu
    simp [t,localFn,(chartAt E z).left_inv hu]
  change fderiv ℝ (localFn E f w) y = _
  rw [heq.fderiv_eq,fderiv_comp y (hs.differentiableAt (by simp))
    h.restrictScalars.differentiableAt,he]
  rfl

theorem dc_change (hf : SmoothAt E f w) (hz : w ∈ (chartAt E z).source) :
    conjugateDiff (diff E f w) =
      (dc (localFn E f z) (chartAt E z w)).compContinuousLinearMap (change E w z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  have h : change E w z ∘ ![v 0] = ![change E w z (v 0)] := by funext i; fin_cases i; rfl
  rw [hv,conjugateDiff_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,h,
    dc_as_comp,Function.comp_apply,conjugateDiff_apply,hf.diff_change hz,
    ContinuousLinearMap.comp_apply,Background.change_I hz]

end Coordinate

def value (p : X → M) (f : M → ℝ) : X → Total E := fun x => put (scalar (f (p x) : ℂ))
def differential (p : X → M) (f : M → ℝ) : X → Total E := fun x => put (first (diff E f (p x)))
def conjugate (p : X → M) (f : M → ℝ) : X → Total E := fun x => put (conjugateDiff (diff E f (p x)))
def hessian (p : X → M) (f : M → ℝ) : X → Total E := fun x => put (levi E f (p x))

namespace Domain
variable (U : Domain E c p)

theorem d_scalar (hp : Continuous p) (hf : Regular E p f) :
    (U.frames C).Derivative c (value p f) (differential p f) := by
  let a : M → E → Piece E 0 := fun z t => scalar (localFn E f z t : ℂ)
  have he : value p f = field p a := by
    funext x
    simp [value,field,a]
  rw [he]
  apply U.chart_derivative C hp (a := a) (t := fun x => first (diff E f (p x)))
  · intro x z hz
    simp [center,a,localFn,(chartAt E _).left_inv (mem_chart_source E (p x)),(chartAt E z).left_inv hz]
    rfl
  · intro x
    let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv
    exact L.contDiff.contDiffAt.comp _ (ofRealCLM.contDiff.contDiffAt.comp _ (hf x))
  · intro x
    have hd := ((hf x).two.differentiableAt (by simp))
    let z := p x
    change extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
      ((ofRealCLM ∘ localFn E f z) y)) (chartAt E z z) = _
    rw [extDeriv_constOfIsEmpty,fderiv_comp _ ofRealCLM.differentiableAt hd,
      ContinuousLinearMap.fderiv]
    rfl

theorem d_conjugate (hp : Continuous p) (hf : Regular E p f) :
    (U.frames C).Derivative c (conjugate p f) (hessian p f) := by
  apply U.chart_derivative C hp (a := fun z => dc (localFn E f z))
    (t := fun x => levi E f (p x))
  · intro x z hz
    exact dc_change (hf x) hz
  · intro x
    rw [dc_as_comp]
    have hv : ContDiffAt ℝ ∞ (localFn E f (p x)) (chartAt E (p x) (p x)) := hf x
    exact conjugateDiff.contDiff.contDiffAt.comp _ (hv.fderiv_right (m := ∞) (by simp))
  · intro x
    rw [levi,ddc_eq_extDeriv]

end Domain
end DivisorNeighborhoods.Kahler
