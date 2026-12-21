module

public import Bridges.Normalized.SmoothCurve
public import ANNSUeda.Boxes

/-!
# The transverse coordinates of a system in ANNS IV.8

The prescribed generator is a projection in an adapted chart. Its
differential in the preferred chart of the surface is therefore nonzero.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.SurfaceModel
open ANNS.ChapterIII ComplexTangent ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] paired manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] {C : Set X} {J : Type} {Ω : Set X}

theorem coord_regular (hs : Smooth C) (A : Cover C J Ω) (j : J)
    (x : X) (hx : x ∈ A.domain j) (hC : x ∈ C) :
    fderiv ℂ (A.coord j ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0 := by
  obtain ⟨P,hp,_,he⟩ := box_at hs A j x ⟨hC,hx⟩
  let c := chartAt (H 2) x
  have hc : x ∈ c.source := mem_chart_source _ _
  have hbox : IsOpen P.box := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hi := P.inverse_holomorphic.contMDiffAt (hbox.mem_nhds hp.2.2)
  have hci : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,H 2) ∞ (c ∘ P.chart.symm) (P.chart x) := by
    have hsc : P.chart.symm (P.chart x) ∈ c.source := by rwa [P.chart.left_inv hp.2.1]
    have hh : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,H 2) ∞ c (P.chart.symm (P.chart x)) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hsc)
    exact hh.comp (P.chart x) ((ofPair (P.chart.symm (P.chart x))).comp (P.chart x) hi)
  have hd : DifferentiableAt ℂ (A.coord j ∘ c.symm) ((c ∘ P.chart.symm) (P.chart x)) := by
    rw [Function.comp_apply,P.chart.left_inv hp.2.1]
    have hf : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (A.coord j) x :=
      ((A.holomorphic j).contMDiffAt ((A.isOpen j).mem_nhds hx)).comp x (toPair x)
    exact (Coordinates.analytic_pull hf).differentiableAt
  let L := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hproj : (A.coord j ∘ c.symm) ∘ (c ∘ P.chart.symm) =ᶠ[𝓝 (P.chart x)] L := by
    filter_upwards [hbox.eventually_mem hp.2.2,
      (P.chart.tendsto_symm hp.2.1).eventually (c.open_source.eventually_mem hc)] with z hz hz'
    change A.coord j (c.symm (c (P.chart.symm z))) = z.2
    rw [c.left_inv hz',← he (P.inverse_mem_domain hz)]
    exact congrArg Prod.snd (P.chart.right_inv (P.product_target hz))
  intro hzero
  change fderiv ℂ (A.coord j ∘ c.symm) (c x) = 0 at hzero
  have h := hproj.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hd (hci.contDiffAt.differentiableAt (by simp)),Function.comp_apply,
    P.chart.left_inv hp.2.1,hzero,ContinuousLinearMap.zero_comp,L.hasFDerivAt.fderiv] at h
  exact zero_ne_one (congrArg (fun T : ℂ × ℂ →L[ℂ] ℂ => T (0,1)) h)

/-- Keep the same domains and equations when passing from an ANNS system
to the local data defining the order in the paper. -/
def transverse (hs : Smooth C) (A : System C J Ω) (j : J) :
    VersionSeven.CurveEquations.Transverse C where
  V := A.domain j
  isOpen := A.isOpen j
  f := A.coord j
  hol := fun x hx =>
    (((A.holomorphic j).contMDiffAt ((A.isOpen j).mem_nhds hx)).comp x
      (toPair x)).contMDiffWithinAt
  locus := fun x hx => (A.zero_iff j x hx).symm
  regular := coord_regular hs A.toCover j

end DivisorNeighborhoods.Gamma.SurfaceModel
