module

public import Bridges.Normalized.Transverse
public import Bridges.Normalized.Germ
public import Bridges.CurveNormalV7

/-!
# The smooth curve and the order of its transverse equations

The adapted charts for the distance comparison also exhibit the curve
as a regular locus in the model used by ANNS V.4.6. Conversely, the
coordinates of any ANNS system define transverse equations on a finite
cover, with the same order on overlaps.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open Bundle Kahler Assembly CurveEquations
open ANNS.ChapterIV.SmoothCurve
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

attribute [local instance] Gamma.SurfaceModel.paired Gamma.SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)

theorem intrinsic_of_hasOrder {Y : Set X} (hk : IsCompact Y) {n : ℕ} :
    letI := h.charted
    letI := h.complex ∞
    Smooth Y → HasOrder Y n → intrinsicOrder h Y n := by
  let := h.charted
  let := h.complex ∞
  rintro hreg ⟨J,Ω,S,hS⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover S.domain S.isOpen S.covers
  refine ⟨↥s,inferInstance,fun i => Gamma.SurfaceModel.transverse hreg S i.val,?_,?_⟩
  · intro q
    obtain ⟨i,hi,hq⟩ := mem_iUnion₂.mp (hs q.property)
    exact ⟨⟨i,hi⟩,hq⟩
  · intro i j q hi hj
    have hx : q.val ∈ Y ∩ (S.domain i.val ∩ S.domain j.val) := ⟨q.property,hi,hj⟩
    exact ⟨_,S.unit_norm i.val j.val q.val hx.2,
      (Gamma.SurfaceModel.order_iff S.toCover i.val j.val q.val hx _ n).mp (hS _ _ _ hx)⟩

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hY : IsCompact (supportOf A D))

include hd hred hs hY in
theorem smooth_curve_anns :
    letI := h.charted
    Smooth (supportOf A D) := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
  let : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let := ChartedSpace.locallyCompactSpace (H 2) X
  let g := Classical.choice (surface_metric (X := X))
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
  let := EMetricSpace.toMetricSpace (fun x y : X =>
    isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
  let : IsRiemannianManifold 𝓘(ℝ,H 2) X := ⟨fun _ _ => rfl⟩
  let F := WeilFrames.choose A hd
  let G := F.frames.equations h
  have charts := G.distanceCharts_of_smoothReduced (smoothReduced_of_submanifold h F hY hred hs)
    (Equations.chartDistance_of_riemannian (supportOf A D))
  intro x hx
  obtain ⟨i,e,he,hsub,hf,hi,hw,_⟩ := charts x hx
  refine ⟨e,he,?_,?_,?_⟩
  · intro y hy
    exact ((hf.contMDiffAt (e.open_source.mem_nhds hy)).comp y
      (Gamma.SurfaceModel.ofPair y)).contMDiffWithinAt
  · intro z hz
    exact ((Gamma.SurfaceModel.toPair (e.symm z)).comp z
      (hi.contMDiffAt (e.open_target.mem_nhds hz))).contMDiffWithinAt
  · intro y hy
    rw [hw y hy]
    exact G.support i y (hsub hy)

end DivisorNeighborhoods.VersionSeven
