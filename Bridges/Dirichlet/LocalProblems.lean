module

public import Bridges.TraceGTSublevelV7
public import Bridges.TraceDirichletLemmaV7

/-!
# The local Dirichlet problems in Lemma 2.3

The cutoff of an arbitrary smooth representative of a weak solution
supplies the right hand side on every regular Stein sublevel.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace

open Set Filter Kahler MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [ConnectedSpace X]
    {rX : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model rX) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model rX) ∞ X]
    {IX : Type} {cX : IX → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model rX)}
    {kX : Kahler.Background (H n) X}
    (N : Kahler.Domain (H n) cX (id : X → X))
    (CX : ANNS.OrientedAtlasIntegral.OrientedCover cX)
    (hkX : kX.IsKahler) (hd : 2 * Fintype.card (Fin n) = rX+1)
    (hv : N.HasVolume CX kX μ)

local notation "mX" => (N.model (b := LinearEquiv.refl ℂ (H n)) CX continuous_id hkX hd hv)
local notation "hΩ" => (OnOpen.pure n Ω)

/-- Boundary regularity, zero trace and integration by parts on the
sublevels for the localized solution in Lemma 2.3. -/
theorem local_boundary_problems (hn : 2 ≤ n) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (F : MetricFrame mX (MetricFrame.Tangent n)) (hF : ∀ x, Function.Bijective (F.frame x))
    (s : SteinCover n Ω) (j : s.ι) (P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)))
    {u : Lp ℝ 2 μ × Lp (MetricFrame.Tangent n) 2 μ} {d : Lp ℝ 2 μ}
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω hΩ u.1 f) :
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    ∀ {κ : Kahler.Form (H n) Ω}, Tensor.Restriction kX κ →
      Nonempty (Tensor.BoundaryProblems μ κ s.weights j ((Ω : Set X) ∩ (s.V j : Set X))
        F.grad ((F.errors s hF (fun i => (F.error_bounds s hF hkΩ i).1)
          (fun i => (F.error_bounds s hF hkΩ i).2)).form F.grad j) P ((F.operators s j).rhs d u)) := by
  let := (hΩ).charted
  let := (hΩ).complex ∞
  intro κ hω
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : μ.IsOpenPosMeasure := PL.Patch.positive_volume kX CX N hkX (by simpa using hd) hv
  have hcharts (W : TopologicalSpace.Opens X) (hW : IsCompact (closure (W : Set X))) :
      LocalEllipticCharts μ W (OnOpen.pure n W) mX := by
    let : IsFiniteMeasure (μ.comap (Subtype.val : W → X)) := finite_volume μ W hW
    exact LocalOperatorCharts.elliptic μ W (OnOpen.pure n W) mX
      (OnOpen.operator_charts mX N hkX hd hv
        (Divergence.coordinate_divergence N CX hkX hd hv (by omega) W))
  have hpc := Poincare.energy_poincare N CX hkX hd hv (by omega)
  let O := (Ω : Set X) ∩ (s.V j : Set X)
  obtain ⟨C₀,hC₀⟩ := local_poincare (μ := μ) (U := O) inter_subset_left hc hkΩ he
    F.grad (MetricFrame.poincare mX F hpc) (localTest F.grad O) (fun _ => rfl)
  obtain ⟨J,hJ⟩ := local_inclusion (localTest F.grad O) (localTest_dense _ _) hC₀
  have hG (l : ℕ) : Nonempty (Tensor.BoundaryIntegration mX P l) := by
    obtain ⟨D⟩ := Tensor.level_charts N CX hkX hd hv P l
    exact D.integration
  have hb := Tensor.frontier_smoothness_v7 F N CX hkX hd hv (by omega) P
    ((F.operators s j).rhs d u)
  have hreg := Tensor.BoundarySmoothness.regularity F hcharts
    (Tensor.FrontierSmoothness.smooth F s j hcharts (by omega) hkX hu hf hb)
  exact Tensor.boundary_problems F s hF (fun i => (F.error_bounds s hF hkΩ i).1)
    (fun i => (F.error_bounds s hF hkΩ i).2) hn hω j hJ hG hreg

end DivisorNeighborhoods.Trace
