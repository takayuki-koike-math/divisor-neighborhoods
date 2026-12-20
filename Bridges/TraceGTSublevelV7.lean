module

public import Bridges.TraceGTSequenceV7
public import Bridges.TraceGTChartV7
public import Bridges.TraceGTReturnV7
public import Bridges.TraceGTDualV7
public import Bridges.TraceGTSmoothV7

/-!
# The sublevel solutions in boundary coordinates

All chart, coefficient, right hand side and zero boundary conditions
for the local estimates are consequences of the sublevel construction.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open Divergence OnOpen
variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (Box r) X]
    [IsManifold 𝓘(ℝ, Box r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    {C : OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    [IsManifold 𝓘(ℂ,H n) ∞ X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame m Z)
    {J : Type} {d : J → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) d (id : X → X)) (j : J) (D : OrientedCover d)
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume D k μ)

open _root_.Metric

include hk hd hv in
theorem half_ball_problem (hn : 1 ≤ n) {p : Box r} {R : ℝ}
    (hR : 0 < R) (ht : closedBall p R ⊆ (d j).target)
    {S : Set X} (ho : IsOpen S) {i : Fin (r+1)}
    (hside : ∀ z ∈ Metric.ball p R, (d j).symm z ∈ S ↔ 0 < z i)
    {b : Lp ℝ 2 μ} {w : Lp ℝ 2 μ × Lp Z 2 μ}
    (hb : WeakPoisson (dirichletGraph μ F.grad S) b w)
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g)
    (he : ∀ᵐ x ∂μ, x ∈ S → b x = g x) :
    ContDiffOn ℝ ∞ (fun z => Divergence.weight (c := d) k j z * g ((d j).symm z))
      (Metric.ball p R) ∧ ∃ v, HalfBallProblem i p R (matrix N k j)
      (fun z => Divergence.weight (c := d) k j z * g ((d j).symm z)) v
      (fun z => w.1 ((d j).symm z)) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have hp' (z) (hz : z ∈ closedBall p R) : 0 < Divergence.weight (c := d) k j z := by
    have hh := N.volume_pos D (by simpa [H] using hd) continuous_id hk hv j z (ht hz)
    rwa [show Module.finrank ℂ (H n) = n by simp [H]] at hh
  have ha := matrix_smooth N j D hk hd hv hn
  have hpos := fun z hz => matrix_positive N k j (ht hz) (hp' z hz)
  have hbt : Metric.ball p R ⊆ (d j).target := ball_subset_closedBall.trans ht
  obtain ⟨t,hs,hlim,hpoint,hscalar,henergy⟩ :=
    ball_graph_sequence F N j D hk hd hv hn hR ht hb.1
  have hsG : ContDiffOn ℝ ∞ (fun z => Divergence.weight (c := d) k j z * g ((d j).symm z))
      (d j).target := by
    have hw : ContDiffOn ℝ ∞ (Divergence.weight (c := d) k j) (d j).target := by
      apply (density_smooth N D hk hd hv j).congr
      exact fun z hz => (congrArg Complex.re (density_spec N D hk hd hv j hz).2).symm
    intro z hz
    exact ((hw.contDiffAt ((d j).open_target.mem_nhds hz)).mul
      ((hg _).comp z ((inverse_smooth N j).contMDiffAt
        ((d j).open_target.mem_nhds hz))).contDiffAt).contDiffWithinAt
  have hm : MemLp (fun z => Divergence.weight (c := d) k j z * g ((d j).symm z))
      2 (volume.restrict (Metric.ball p R)) :=
    (memLp_two_iff_integrable_sq ((hsG.continuousOn.mono hbt).aestronglyMeasurable
      measurableSet_ball)).mpr ((((hsG.continuousOn.mono ht).pow 2).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  refine ⟨hsG.mono hbt,fun a => (t a).val ∘ (d j).symm,hR,fun l q => (ha l q).mono hbt,hpos,
    Poincare.lower_bound (isCompact_closedBall p R) (matrix N k j)
      (fun l q => (ha l q).continuousOn.mono ht) hpos,hm,?_,?_,hscalar,henergy,
    ball_ae N j D hk hd hv hR ht hpoint,
    ball_duality F N j D hk hd hv hn hR ht ho hside hb hg.continuous he t hlim⟩
  · intro a z hz
    exact (((t a).val.contMDiff _).comp z ((inverse_smooth N j).contMDiffAt
      ((d j).open_target.mem_nhds (ht hz)))).contDiffAt
  · intro a z hz hi
    have hn' : (d j).symm z ∉ tsupport ((t a).val : X → ℝ) :=
      fun h => hi.not_gt ((hside z hz).mp (hs a h))
    exact (notMem_tsupport_iff_eventuallyEq.mp hn').comp_tendsto
      ((d j).continuousAt_symm (hbt hz))

include hk hd hv in
/-- The consequence of GT 8.13 for the actual weak solutions on the
regular Stein sublevels in Lemma 2.3. -/
theorem frontier_smoothness_v7 (hn : 1 ≤ n)
    {U : Set X} (P : SteinPotential n U) (rhs : Lp ℝ 2 μ) :
    FrontierSmoothness μ F.grad P rhs := by
  intro l hload w hw x hx
  obtain ⟨g,hg,he⟩ := hload
  have he' : ∀ᵐ y ∂μ, y ∈ P.sublevel l → ((4 * Real.pi) • rhs : Lp ℝ 2 μ) y = g y := by
    filter_upwards [he,Lp.coeFn_smul (4 * Real.pi) rhs] with y hy hy' h
    rw [hy',Pi.smul_apply,smul_eq_mul,hy h]
  obtain ⟨A⟩ := oriented_level N D hk hd hv P l
  obtain ⟨q,i,R,hx',_,hR,ht,hside⟩ := A.half_ball hx
  obtain ⟨hsg,v,hv'⟩ := half_ball_problem F A.domain q A.atlas.cover hk hd (A.hasVolume hd)
    hn hR ht (P.sublevel_open l) hside hw hg he'
  obtain ⟨V,f,hV,hp',hf,heq⟩ := hv'.representative hsg
  exact ball_representative A.domain q A.atlas.cover hk hd (A.hasVolume hd)
    hx' hR ht (P.sublevel_open l) hside hV hp' hf heq

end DivisorNeighborhoods.Trace.Tensor
