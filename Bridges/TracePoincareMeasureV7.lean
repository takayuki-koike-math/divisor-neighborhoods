module

public import Bridges.TracePoincareMetricV7

/-!
# Integrals on the coordinate balls of Lemma 2.1

Apply the restricted volume formula to the open image of a ball.
The closed ball lies inside the chart, so this open image has compact
closure and its measure is finite.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Poincare
open Set Filter Kahler Exterior MeasureTheory
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

local notation "Box" => ANNS.BoxFormStokes.Model
open Divergence OnOpen

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    {k : Kahler.Background (H n) X} (l : I)

variable [IsManifold 𝓘(ℂ,H n) ∞ X] [ChartedSpace (Box r) X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (C : OrientedCover c)
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)

include hk hd hv in
theorem ball_integral {p : Box r} {R : ℝ} (hR : 0 < R)
    (ht : Metric.closedBall p R ⊆ (c l).target) {f : X → ℝ} (hf : Continuous f) :
    (∫ x in (c l).symm '' Metric.ball p R, f x ∂μ) =
      ∫ z in Metric.ball p R, weight (c := c) k l z * f ((c l).symm z) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  have hd' : 2*n = r+1 := by simpa using hd
  have : μ.IsOpenPosMeasure := PL.Patch.positive_volume k C N hk hd' hv
  have hv' := N.charts C (by simpa [H] using hd) hv
  rw [show Module.finrank ℂ (H n) = n by simp [H]] at hv'
  have hb : Metric.ball p R ⊆ (c l).target := Metric.ball_subset_closedBall.trans ht
  let Ω : TopologicalSpace.Opens X := ⟨(c l).symm '' Metric.ball p R,
    (c l).symm.isOpen_image_of_subset_source Metric.isOpen_ball hb⟩
  have hcompact : IsCompact (closure (Ω : Set X)) :=
    ((isCompact_closedBall p R).image_of_continuousOn
      ((c l).continuousOn_symm.mono ht)).closure_of_subset (image_mono Metric.ball_subset_closedBall)
  have : IsFiniteMeasure (μ.comap (Subtype.val : Ω → X)) := finite_volume μ Ω hcompact
  let x : Ω := ⟨(c l).symm p, p, Metric.mem_ball_self hR, rfl⟩
  let e := opChart x (c l)
  have hs : e.source = (c l).symm '' Metric.ball p R := by
    refine inter_eq_self_of_subset_right ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (c l).map_target (hb hz)
  have he : e.target = Metric.ball p R := by
    ext z
    refine (target_iff (show Nonempty Ω from ⟨x⟩) (c := c) l z).trans ?_
    constructor
    · rintro ⟨hz,w,hw,heq⟩
      rwa [← (c l).symm.injOn (hb hw) hz heq]
    · exact fun hz => ⟨hb hz,z,hz,rfl⟩
  have hc : ContinuousOn (fun z => (density c k l z : ℝ)) e.target :=
    (density_smooth N C hk hd hv l).continuousOn.mono (he.symm ▸ hb)
  have hρ (z : Box r) (hz : z ∈ e.target) :
      ((density c k l z : ℝ) : ℂ) = topIn id c (volumeField k id n) l z :=
    (density_spec N C hk hd hv l hz.1).2
  have hvb := operator_volume x l hv' _ hc hρ
  have hm : Measurable e.symm := measurable_subtypeVal.comp (measurable_back x (c l))
  have hw : AEMeasurable (fun z => (density c k l z : ℝ≥0∞)) (volume.restrict e.target) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (hc.aemeasurable e.open_target.measurableSet).ennreal_ofReal
  rw [← hs,← he,hvb,integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
  apply setIntegral_congr_fun e.open_target.measurableSet
  intro z hz
  have hh : e.symm z = (c l).symm z := back_val x _ hz
  have hreal : (density c k l z : ℝ) = weight (c := c) k l z := congrArg Complex.re (hρ z hz)
  change (density c k l z : ℝ≥0∞).toReal • f (e.symm z) = _
  rw [ENNReal.coe_toReal,smul_eq_mul,hh,hreal]

end DivisorNeighborhoods.Trace.Poincare
