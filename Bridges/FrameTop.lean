module

public import Bridges.Primitives

/-!
# Kähler coefficients in the ANNS real charts

The chosen point frames need not vary continuously. Quotients of the
two actual top forms are computed on the same real frame in each chart.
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

open ANNS.ManifoldExteriorDerivative
namespace PointFrames
variable (L : PointFrames n X E)

open ANNS.BoxFormStokes
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : X → E ≃ₗ[ℂ] (ι → ℂ))

def pointBasis (x : X) : Module.Basis (Fin (n+1)) ℝ E :=
  (Pi.basisFun ℝ (Fin (n+1))).map (L x).toLinearEquiv

def chartBasis (C : OrientedAtlasIntegral.OrientedCover c) (i : A) {y : Model n} (hy : y ∈ (c i).target) :
    Module.Basis (Fin (n+1)) ℝ E :=
  (Pi.basisFun ℝ (Fin (n+1))).map
    ((inverseTangentEquiv (c i) (C.smooth i) hy).trans (L ((c i).symm y))).toLinearEquiv

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem coefficient_chart (i : A) {y : Model n} (hy : y ∈ (c i).target) (a : X → Total E) :
    L.coefficient c a i y = part (n+1) (a ((c i).symm y)) (L.chartBasis C i hy) := by
  change part (n+1) (pull (L.tangent (c i) y) (a ((c i).symm y))) (frame n) = _
  rw [part_pull,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (part (n+1) (a ((c i).symm y)))
  funext j
  rw [chartBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  rfl

def top (x : X) := readTop (b x) (L.pointBasis x)

def reference (b : X → E ≃ₗ[ℂ] (ι → ℂ)) : X → Total E := fun x => vol (b x)

include C in
theorem coord_spec (hd : 2 * Fintype.card ι = n+1)
    (i : A) {y : Model n} (hy : y ∈ (c i).target) (a : X → Total E) :
    L.coefficient c a i y =
      L.top b ((c i).symm y) (a ((c i).symm y)) * L.coefficient c (reference b) i y := by
  rw [L.coefficient_chart C i hy,L.coefficient_chart C i hy,reference,top,
    readTop_spec _ (L.pointBasis _) hd,ContinuousAlternatingMap.smul_apply,smul_eq_mul]

include C in
theorem reference_ne (hd : 2 * Fintype.card ι = n+1)
    (i : A) {y : Model n} (hy : y ∈ (c i).target) :
    L.coefficient c (reference b) i y ≠ 0 := by
  rw [L.coefficient_chart C i hy]
  exact top_nonzero _ _ hd

include C in
theorem reference_real (hd : 2 * Fintype.card ι = n+1)
    (i : A) {y : Model n} (hy : y ∈ (c i).target) :
    (L.coefficient c (reference b) i y).im = 0 := by
  rw [L.coefficient_chart C i hy]
  exact volume_real _ _ hd

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem chart_continuous {a t : X → Total E} (ha : L.Derivative c a t)
    (i : A) : ContinuousOn (L.coefficient c a i) (c i).target := by
  have he := (L.smooth_part ha (n+1) i).continuousOn
  rw [L.component_chart] at he
  exact (ANNS.ExteriorPairing.evaluate (frame n)).continuous.comp_continuousOn he

include C in
theorem top_continuous (hd : 2 * Fintype.card ι = n+1)
    (hv : L.Derivative c (reference b) 0) {a t : X → Total E} (ha : L.Derivative c a t) :
    Continuous (fun x => L.top b x (a x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := C.covers x
  have hy := (c i).map_source hi
  have hq := (L.chart_continuous ha i).div (L.chart_continuous hv i)
    (fun _ h => L.reference_ne C b hd i h)
  apply ((hq.continuousAt ((c i).open_target.mem_nhds hy)).comp (x := x)
    ((c i).continuousAt hi)).congr_of_eventuallyEq
  filter_upwards [(c i).open_source.mem_nhds hi] with z hz
  have ht := (c i).map_source hz
  rw [Function.comp_apply, Pi.div_apply, L.coord_spec C b hd i ht, mul_div_cancel_right₀ _
    (L.reference_ne C b hd i ht),(c i).left_inv hz]

end PointFrames
end DivisorNeighborhoods.Kahler
