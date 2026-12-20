module

public import Bridges.TracePoincareComparisonV7
public import Bridges.TraceFrontierSmoothV7

/-!
# Almost everywhere agreement on the half-balls of Lemma 2.3

In an adapted chart the Kähler density is strictly positive throughout
the ball. Thus the sublevel solution can be read in Lebesgue coordinates
and a smooth local representative on the positive side descends to X.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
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
/-- On the open image of the ball the ambient measure is the pushforward
of a measure equivalent to Lebesgue measure on the ball. -/
private theorem ball_measure {p : Box r} {R : ℝ} (hR : 0 < R)
    (ht : Metric.closedBall p R ⊆ (c l).target) :
    ∃ (b : Box r → X) (ν : Measure (Box r)), Measurable b ∧
      EqOn b (c l).symm (Metric.ball p R) ∧
      μ.restrict ((c l).symm '' Metric.ball p R) = ν.map b ∧
      volume.restrict (Metric.ball p R) ≪ ν ∧ ν ≪ volume.restrict (Metric.ball p R) := by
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
  have hc : ContinuousOn (fun z => (OnOpen.density c k l z : ℝ)) e.target :=
    (density_smooth N C hk hd hv l).continuousOn.mono (he.symm ▸ hb)
  have hρ (z : Box r) (hz : z ∈ e.target) :
      ((OnOpen.density c k l z : ℝ) : ℂ) = topIn id c (volumeField k id n) l z :=
    (density_spec N C hk hd hv l hz.1).2
  have hvb := operator_volume x l hv' _ hc hρ
  have hm : Measurable e.symm := measurable_subtypeVal.comp (measurable_back x (c l))
  have hw : AEMeasurable (fun z => (OnOpen.density c k l z : ℝ≥0∞)) (volume.restrict e.target) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (hc.aemeasurable e.open_target.measurableSet).ennreal_ofReal
  refine ⟨e.symm,_,hm,fun z hz => back_val x _ (show z ∈ e.target from he.symm ▸ hz),
    hs ▸ hvb,?_,?_⟩
  · rw [← he]
    apply withDensity_absolutelyContinuous' hw
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
    exact ENNReal.coe_ne_zero.mpr (density_spec N C hk hd hv l hz.1).1.ne'
  · rw [← he]
    exact withDensity_absolutelyContinuous _ _

include hk hd hv in
/-- Read an ambient almost everywhere assertion on the coordinate ball. -/
theorem ball_ae {p : Box r} {R : ℝ} (hR : 0 < R)
    (ht : Metric.closedBall p R ⊆ (c l).target) {Q : X → Prop}
    (hQ : ∀ᵐ y ∂μ, Q y) :
    ∀ᵐ z ∂volume.restrict (Metric.ball p R), Q ((c l).symm z) := by
  obtain ⟨b,ν,hm,hb,hvol,hac,_⟩ := ball_measure N l C hk hd hv hR ht
  have h := ae_restrict_of_ae (s := (c l).symm '' Metric.ball p R) hQ
  rw [hvol] at h
  filter_upwards [ae_restrict_mem measurableSet_ball,
    hac.ae_le (ae_of_ae_map hm.aemeasurable h)] with z hz hz'
  exact hb hz ▸ hz'

include hk hd hv in
/-- Transfer a smooth representative on the positive half-ball back
to the original manifold, with equality required only inside S. -/
theorem ball_representative {x : X} (hx : x ∈ (c l).source) {R : ℝ} (hR : 0 < R)
    (ht : Metric.closedBall (c l x) R ⊆ (c l).target) {S : Set X} (ho : IsOpen S)
    {i : Fin (r+1)} (hside : ∀ z ∈ Metric.ball (c l x) R, (c l).symm z ∈ S ↔ 0 < z i)
    {u : Lp ℝ 2 μ} {V : Set (Box r)} (hV : IsOpen V) (hp : c l x ∈ V)
    {f : Box r → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ᵐ z ∂volume.restrict (Metric.ball (c l x) R), z ∈ V → 0 < z i → u ((c l).symm z) = f z) :
    LocalRepresentative n μ S u x := by
  classical
  let e := c l
  let B := Metric.ball (e x) R
  let W := e.symm '' B
  have hB : B ⊆ e.target := Metric.ball_subset_closedBall.trans ht
  have hW : IsOpen W := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hB
  have hs : W ⊆ e.source := image_subset_iff.mpr fun _ hz => e.map_target (hB hz)
  let D := W ∩ e ⁻¹' V
  have hD : IsOpen D := (e.continuousOn.mono hs).isOpen_inter_preimage hW hV
  have hF := hf.contMDiff.comp_contMDiffOn ((coord_smooth N l).mono
    (show D ⊆ e.source from inter_subset_left.trans hs))
  let g := D.piecewise (f ∘ e) (fun _ => 0)
  have hg : Measurable g :=
    hF.continuousOn.measurable_piecewise continuousOn_const hD.measurableSet
  obtain ⟨b,ν,hm,hb,hvol,_,hac⟩ := ball_measure N l C hk hd hv hR ht
  have h : ∀ᵐ y ∂μ.restrict W, y ∈ D ∩ S → u y = g y := by
    rw [hvol]
    apply (ae_map_iff hm.aemeasurable ((hD.inter ho).measurableSet.imp
      (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable hg))).mpr
    apply hac.ae_le
    filter_upwards [ae_restrict_mem measurableSet_ball,he] with z hz heq
    rw [hb hz]
    intro hy
    have hzV : z ∈ V := by
      have hv' : e (e.symm z) ∈ V := hy.1.2
      rwa [e.right_inv (hB hz)] at hv'
    unfold g
    rw [heq hzV ((hside z hz).mp hy.2),piecewise_eq_of_mem _ _ _ hy.1,Function.comp_apply,
      e.right_inv (hB hz)]
  refine ⟨D,f ∘ e,hD,⟨⟨e x,Metric.mem_ball_self hR,e.left_inv hx⟩,hp⟩,hF,?_⟩
  filter_upwards [(ae_restrict_iff' hW.measurableSet).mp h] with y hy
  intro hy'
  exact (hy hy'.1.1 hy').trans (piecewise_eq_of_mem _ _ _ hy'.1)

end DivisorNeighborhoods.Trace.Tensor
