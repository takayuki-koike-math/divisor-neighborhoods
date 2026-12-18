module

public import Bridges.AtlasDifferential
public import Bridges.Background

/-!
# Tangent frames from a real chart presentation of the domain

Use only the ordinary maps from real atlas coordinates to the complex
point chart. ANNS tangent transition maps make the resulting frames
independent of the real chart chosen at the point.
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


def patch (E : Type) [TopologicalSpace E] [ChartedSpace E M] (p : X → M)
    (d : OpenPartialHomeomorph X (Model n)) (z : M) : Model n → E :=
  chartAt E z ∘ p ∘ d.symm

/-- The inclusion, expressed from real chart i to the complex chart
at the image point, is a local diffeomorphism. -/
structure Domain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (c : A → OpenPartialHomeomorph X (Model n)) (p : X → M) : Prop where
  smooth : ∀ i y, y ∈ (c i).target →
    ContDiffAt ℝ ∞ (patch E p (c i) (p ((c i).symm y))) y
  regular : ∀ i y, y ∈ (c i).target →
    Function.Bijective (fderiv ℝ (patch E p (c i) (p ((c i).symm y))) y)

namespace Domain

variable (U : Domain E c p)

def iso (U : Domain E c p) (i : A) {y : Model n} (hy : y ∈ (c i).target) :
    Model n ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ (patch E p (c i) (p ((c i).symm y))) y).toLinearMap
    (U.regular i y hy)).toContinuousLinearEquiv

def index (C : OrientedAtlasIntegral.OrientedCover c) (x : X) : A := (C.covers x).choose

def frames (U : Domain E c p) (C : OrientedAtlasIntegral.OrientedCover c) : PointFrames n X E :=
  fun x =>
    let j := index C x
    let hy : c j x ∈ (c j).target := (c j).map_source (C.covers x).choose_spec
    (inverseTangentEquiv (c j) (C.smooth j) hy).symm.trans (U.iso j hy)

omit [FiniteDimensional ℝ E] in
include U in
theorem transition (hs : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, Model n) ∞ X)
    (i j : A) {y : Model n} (ht : y ∈ ((c i).symm.trans (c j)).source) :
    fderiv ℝ (patch E p (c i) (p ((c i).symm y))) y =
      (fderiv ℝ (patch E p (c j) (p ((c i).symm y))) ((c i).symm.trans (c j) y)).comp
        (fderiv ℝ ((c i).symm.trans (c j)) y) := by
  let x := (c i).symm y
  let t := (c i).symm.trans (c j)
  have hx : x ∈ (c j).source := ht.2
  have hj : t y ∈ (c j).target := (c j).map_source hx
  have hdiff := (SmoothChartLocalLp.transition_smooth (c i) (c j) (hs i)
    (hs j)).contDiffAt (t.open_source.mem_nhds ht)
  have hpt : (c j).symm (t y) = x := (c j).left_inv hx
  have he : patch E p (c i) (p x) =ᶠ[𝓝 y] patch E p (c j) (p x) ∘ t := by
    filter_upwards [t.open_source.mem_nhds ht] with u hu
    change chartAt E (p x) (p ((c i).symm u)) =
      chartAt E (p x) (p ((c j).symm ((c j) ((c i).symm u))))
    rw [(c j).left_inv (show (c i).symm u ∈ (c j).source from hu.2)]
  have hd := U.smooth j (t y) hj
  rw [hpt] at hd
  change fderiv ℝ (patch E p (c i) (p x)) y = _
  rw [he.fderiv_eq,fderiv_comp y (hd.differentiableAt (by simp))
    (hdiff.differentiableAt (by simp))]

omit [FiniteDimensional ℝ E] in
theorem tangent (i : A) {y : Model n} (hy : y ∈ (c i).target) :
    (U.frames C).tangent (c i) y = fderiv ℝ (patch E p (c i) (p ((c i).symm y))) y := by
  let x := (c i).symm y
  let j := index C x
  have hx : x ∈ (c j).source := (C.covers x).choose_spec
  let t := (c i).symm.trans (c j)
  have ht : y ∈ t.source := ⟨hy,hx⟩
  have hj : t y ∈ (c j).target := (c j).map_source hx
  have hpt : (c j).symm (t y) = x := (c j).left_inv hx
  rw [U.transition C.smooth i j ht]
  apply ContinuousLinearMap.ext
  intro v
  have hT := inverseTangent_transition (c i) (c j) (C.smooth i) (C.smooth j) ht
  let B := inverseTangentEquiv (c j) (C.smooth j) hj
  have hr : B.symm (inverseTangent (c i) y v) = fderiv ℝ t y v := by
    rw [hT]
    exact B.symm_apply_apply _
  change U.iso j hj (B.symm (inverseTangent (c i) y v)) =
    fderiv ℝ (patch E p (c j) (p x)) (t y) (fderiv ℝ t y v)
  rw [hr]
  change fderiv ℝ (patch E p (c j) (p ((c j).symm (t y)))) (t y) _ = _
  rw [hpt]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

omit [FiniteDimensional ℝ E] [ChartedSpace (Model n) X] in
theorem patch_change (hp : Continuous p) (i : A) {y : Model n} (hy : y ∈ (c i).target)
    (hd : ContDiffAt ℝ ∞ (patch E p (c i) (p ((c i).symm y))) y)
    {z : M} (hz : p ((c i).symm y) ∈ (chartAt E z).source) :
    fderiv ℝ (patch E p (c i) z) y =
      (change E (p ((c i).symm y)) z).comp (fderiv ℝ (patch E p (c i) (p ((c i).symm y))) y) := by
  let w := p ((c i).symm y)
  let f := patch E p (c i) w
  let r := chartAt E z ∘ (chartAt E w).symm
  have h : AnalyticAt ℂ r (f y) := Gluing.analytic_change (mem_chart_source E w) hz
  have hcont := hp.continuousAt.comp (x := y) ((c i).continuousAt_symm hy)
  have he : patch E p (c i) z =ᶠ[𝓝 y] r ∘ f := by
    filter_upwards [hcont.eventually ((chartAt E w).open_source.eventually_mem
      (mem_chart_source E w))] with t ht
    change chartAt E z (p ((c i).symm t)) =
      chartAt E z ((chartAt E w).symm (chartAt E w (p ((c i).symm t))))
    rw [(chartAt E w).left_inv (show p ((c i).symm t) ∈ (chartAt E w).source from ht)]
  rw [he.fderiv_eq,fderiv_comp y h.restrictScalars.differentiableAt
    (hd.differentiableAt (by simp))]
  rfl

omit [FiniteDimensional ℝ E] in
theorem change_tangent (hp : Continuous p) (i : A) {y : Model n} (hy : y ∈ (c i).target)
    {z : M} (hz : p ((c i).symm y) ∈ (chartAt E z).source) :
    fderiv ℝ (patch E p (c i) z) y =
      (change E (p ((c i).symm y)) z).comp ((U.frames C).tangent (c i) y) := by
  rw [U.tangent C i hy]
  exact patch_change hp i hy (U.smooth i y hy) hz

end Domain
end DivisorNeighborhoods.Kahler
