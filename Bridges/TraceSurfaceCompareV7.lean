module

public import Bridges.TraceSurfaceDensityV7
public import Bridges.TraceSurfaceChartV7
public import Bridges.TraceSurfaceCycleV7

/-!
# The ANNS self-intersection in the Kähler measure of v7

First integrate a test supported in a divisor frame and a chart.
The compact support of the initial Chern form then allows summation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface
open ANNS.ChapterIII ComplexTangent ComplexGeometry MeasureTheory TopologicalSpace Set
open Exterior Kahler AnalyticGeometry DivisorMetric
open HolBundle HolBundle.Presentation Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR.Pairing HodgeVolume Bidegree.WithFrame
open scoped TensorProduct Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5400

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {A : ComplexGeometry.Atlas X} {D : Weil.Divisor A.object}
    (a : A.Pure 2) (F : Lecture.WeilFrames A D) (g : (divisorBundle D).data.Metric)

local notation "L" => (divisorBundle D)

local notation "Box" => ANNS.BoxFormStokes.Model
variable [ChartedSpace (Box 3) X] [IsManifold 𝓘(ℝ,Box 3) ∞ X]
    {μ : Measure X} {I : Type} {c : I → OpenPartialHomeomorph X (Box 3)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}

variable [IsFiniteMeasureOnCompacts μ]

theorem square_integral (G : Fundamental.Metric a) (hg : CompactSupport.Adapted D g) :
    letI := a.charted
    ∀ {k : Kahler.Background (H 2) X} (N : Kahler.Domain (H 2) c (id : X → X))
      (_hk : k.IsKahler), N.HasVolume C k μ →
    ∀ (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H 2))) (v : m.B),
    (∀ y, m.ev y v = put ((reference a F g).curvature F.cover y)) →
    IsCompact (m.rep.support v) →
    (ChernProduct.intersection G g g).re = m.rep.functional (v * v) := by
  let := a.charted
  let := a.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  intro k N hk hv m v he hc
  refine surface_integral G L g m (v*v) hg.curvature_support
    (m.rep.integration.mul_left v (b := v) hc) ?_
  intro x
  refine ⟨F.base x,(divisorBundle D).data.localFrame (equation F x),F.mem x,?_⟩
  intro d χ hχ hcomp hs
  obtain ⟨T,ht⟩ := Lecture.lebesgue_frame (k := 3) (n := 2) rfl
  let f := χ * m.coeff (v*v)
  have hsub : tsupport f ⊆ (a.coord x).source := by
    apply Set.Subset.trans _ (show tsupport χ ⊆ (a.coord x).source from
      fun y hy => (hs hy).1)
    apply closure_mono
    intro y hy hz
    apply hy
    change χ y * _ = 0
    rw [show χ y = 0 from hz,zero_mul]
  have hi := integral_chart k C N hk hv x f (hχ.mul (m.continuous _))
    (HasCompactSupport.mul_right hcomp) hsub T ht
  refine hi.trans ?_
  let S : Set (H 2) := (a.coord x).target ∩ (a.coord x).symm ⁻¹' (d.base : Set X)
  have hS : MeasurableSet S := (a.coord x).symm.isOpen_inter_preimage d.base.isOpen |>.measurableSet
  change (∫ z in (a.coord x).target, f ((a.coord x).symm z) * _) =
    ∫ z in S, χ ((a.coord x).symm z) *
      surfaceDensity L g a x ((divisorBundle D).data.localFrame (equation F x)) z
  rw [← integral_indicator (a.coord x).open_target.measurableSet,← integral_indicator hS]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ S
  · have hz' : z ∈ (a.coord x).target := hz.1
    have hy : (a.coord x).symm z ∈ d.base := hz.2
    have hd := density_eq a F g x ((a.coord x).symm z) hy.1 hy.2 T ht m v (he _)
    rw [(a.coord x).right_inv hz'] at hd
    rw [indicator_of_mem hz',indicator_of_mem hz,hd]
    exact mul_assoc _ _ _
  rw [indicator_of_notMem hz]
  by_cases hz' : z ∈ (a.coord x).target
  · have h0 : (a.coord x).symm z ∉ tsupport χ := fun h => hz ⟨hz',hs h⟩
    rw [indicator_of_mem hz']
    unfold f
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport h0,zero_mul,zero_mul]
  exact indicator_of_notMem hz' _

end DivisorNeighborhoods.Trace.Surface
