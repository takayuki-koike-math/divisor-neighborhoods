module

public import Bridges.TracePoincareV7
public import Bridges.TraceZeroGraphV7

/-!
# Lemma 2.1 from the Kähler form on the connected ambient manifold
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000

open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    (Ω : TopologicalSpace.Opens X)

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [ConnectedSpace X]

local notation "hΩ" => (OnOpen.pure n Ω)

/-- The integral identity holds against every Dirichlet test as in v7.
The weak solution is unique for every load in L² on Ω and has a smooth
representative whenever the load does. The real coordinates, volume
and frame are chosen before the load. -/
theorem lemma_2_1_of_kahler_form {kX : Kahler.Background (H n) X}
    (hkX : kX.IsKahler) (hn : 2 ≤ n) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    let hd : 2 * Fintype.card (Fin n) = 2*n-1+1 := by rw [Fintype.card_fin]; omega
    let G := (Ambient.realize hkX hd).some
    letI := G.charts
    letI := G.smooth
    let μ := G.μ
    letI := G.finite
    let mX := G.domain.model (b := LinearEquiv.refl ℂ (H n)) G.cover continuous_id hkX hd G.volume
    ∃ F : MetricFrame mX (MetricFrame.Tangent n), (∀ x, Function.Bijective (F.frame x)) ∧
    (∀ u ∈ dirichletGraph μ F.grad (Ω : Set X), ∀ v ∈ dirichletGraph μ F.grad (Ω : Set X),
      (∀ᵐ x ∂μ.restrict (Ω : Set X), u.1 x = v.1 x) → u = v) ∧
    ∀ b : X → ℝ, MemLp b 2 (μ.restrict (Ω : Set X)) →
    let sol := fun u : Lp ℝ 2 μ × Lp (MetricFrame.Tangent n) 2 μ =>
      u ∈ dirichletGraph μ F.grad (Ω : Set X) ∧
      ∀ v ∈ dirichletGraph μ F.grad (Ω : Set X),
        (∫ x in (Ω : Set X), ⟪u.2 x,v.2 x⟫_ℝ ∂μ) =
          -(∫ x in (Ω : Set X), b x * v.1 x ∂μ)
    (∃! u, sol u) ∧
      (letI := (hΩ).charted
       ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (fun x : Ω => b x) →
         ∀ u, sol u → ∃ g, SmoothRepresentative μ Ω hΩ u.1 g) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro hd G
  let := G.charts
  let := G.smooth
  intro μ
  let := G.finite
  intro mX
  have hn' : 1 ≤ n := by omega
  obtain ⟨F,hF⟩ := MetricFrame.exists_frame mX hn'
  have hpc := MetricFrame.poincare mX F
    (Poincare.energy_poincare G.domain G.cover hkX hd G.volume hn')
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  have : IsFiniteMeasure (μ.comap (Subtype.val : Ω → X)) := finite_volume μ Ω hkΩ
  have op := OnOpen.operator_charts mX G.domain hkX hd G.volume
    (Divergence.coordinate_divergence G.domain G.cover hkX hd G.volume hn' Ω)
  have reg := LocalInteriorRegularity.global μ Ω hΩ (LocalEllipticCharts.regularity μ Ω hΩ F
    (LocalOperatorCharts.elliptic μ Ω hΩ mX op))
  refine ⟨F,hF,fun _ hu _ hv => Tensor.graph_eq_of_ae F Ω.isOpen hu hv,fun b hb => ?_⟩
  intro sol
  have ho := Ω.isOpen.measurableSet
  have h0 : MemLp ((Ω : Set X).indicator b) 2 μ :=
    (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hb
  let f := h0.toLp _
  have hsol (u) : sol u ↔ WeakPoisson (dirichletGraph μ F.grad Ω) f u := by
    apply and_congr_right
    intro _
    refine forall_congr' fun v => forall_congr' fun hv => ?_
    have hgrad : ⟪u.2,v.2⟫_ℝ = ∫ x in (Ω : Set X), ⟪u.2 x,v.2 x⟫_ℝ ∂μ := by
      rw [L2.inner_def,← integral_indicator ho]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [Tensor.gradient_exterior F Ω.isOpen hv] with x hx
      by_cases h : x ∈ Ω
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,hx h,inner_zero_right]
    have hload : ⟪f,v.1⟫_ℝ = ∫ x in (Ω : Set X), b x * v.1 x ∂μ := by
      rw [L2.inner_def,← integral_indicator ho]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [h0.coeFn_toLp] with x hx
      rw [show f x = _ from hx,Real.inner_apply]
      by_cases h : x ∈ Ω
      · rw [indicator_of_mem h,indicator_of_mem h]
      · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
    rw [hgrad,hload]
  constructor
  · simp_rw [hsol]
    exact lemma_2_1_v7 μ F.grad hpc hc hkΩ he f
  let := (hΩ).charted
  intro hs u hu
  have hrep : SmoothRepresentative μ Ω hΩ f (fun x : Ω => b x) := by
    refine ⟨hs,?_⟩
    filter_upwards [h0.coeFn_toLp] with x hx
    exact fun hx' => hx.trans (indicator_of_mem hx' b)
  exact reg f ⟨_,hrep⟩ u ((hsol u).mp hu)

end DivisorNeighborhoods.Trace
