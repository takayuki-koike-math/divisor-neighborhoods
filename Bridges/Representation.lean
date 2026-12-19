module

public import Bridges.ChartMeasure
public import Bridges.FrameTop
public import Bridges.PrimitiveC

/-!
# Realization of the two Stokes formulas

Build the additive functional, support and both local primitives, and
identify its values on compactly supported forms with integrals of
their real top coefficients.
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
open MeasureTheory Bundle TopologicalSpace
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [MeasurableSpace X] [OpensMeasurableSpace X]
    [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : X → E ≃ₗ[ℂ] (ι → ℂ))


def scalarPart (a : X → Total E) : X → ℝ := fun x => (L.top b x (a x)).re

omit [OpensMeasurableSpace X] [T2Space X] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] [MeasurableSpace X] in
theorem vanishes {a : X → Total E} {K : Set X} (hs : support a ⊆ K)
    (x : X) (hx : x ∉ K) : L.top b x (a x) = 0 := by
  have h : a x = 0 := by
    by_contra hne
    exact hx (hs (subset_closure hne))
  rw [h,map_zero]

omit [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X] in
include C in
theorem scalar_integrable (hd : 2 * Fintype.card ι = n+1)
    (hv : L.Derivative c (reference b) 0) {a t : X → Total E} (ha : L.Derivative c a t)
    (hs : IsCompact (support a)) : Integrable (L.scalarPart b a) ν := by
  apply (Complex.continuous_re.comp (L.top_continuous C b hd hv ha)).integrable_of_hasCompactSupport
  refine hs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ isClosed_closure)
  intro x hx
  by_contra h
  exact hx (congrArg Complex.re (L.vanishes b Subset.rfl x h))

variable (hd : 2 * Fintype.card ι = n+1)
    (hr : ∀ x, Real11 (omega (b x))) (hv : L.Derivative c (reference b) 0)
    (hν : VolumeCharts c volume ν (L.coefficient c (reference b)))

def functional (C : OrientedAtlasIntegral.OrientedCover c) (L : PointFrames n X E)
    (b : X → E ≃ₗ[ℂ] (ι → ℂ)) (ν : Measure X) : (L.pair C).forms →+ ℝ where
  toFun a := extended ν (L.scalarPart b a.val)
  map_zero' := by
    have hz : L.scalarPart b 0 = 0 := by funext x; simp [scalarPart]
    exact (congrArg (extended ν) hz).trans (map_zero _)
  map_add' a t := by
    have he : L.scalarPart b (a.val + t.val) = L.scalarPart b a.val + L.scalarPart b t.val := by
      funext x
      simp [scalarPart]
    exact (congrArg (extended ν) he).trans (map_add _ _ _)

omit [IsManifold 𝓘(ℝ, BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X] in
include hd hv in
theorem integral_eq (a : (L.pair C).forms) (hs : IsCompact (support a.val)) :
    L.functional C b ν a = ∫ x, L.scalarPart b a.val x ∂ν :=
  extended_eq ν (L.scalar_integrable C b hd hv (t := ((L.pair C).calculus.d a).val)
    ((L.pair C).d_spec a) hs)

def representation (C : OrientedAtlasIntegral.OrientedCover c) (L : PointFrames n X E)
    (b : X → E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hr : ∀ x, Real11 (omega (b x))) (hv : L.Derivative c (reference b) 0)
    (hν : VolumeCharts c volume ν (L.coefficient c (reference b))) :
    Atlas.Representation (L.pair C).calculus C where
  support a := support a.val
  closed _ := isClosed_closure
  product a t := by
    apply closure_mono
    intro x hx ht
    apply hx
    change a.val x * t.val x = 0
    rw [ht,mul_zero]
  dsupp a := L.support_derivative C ((L.pair C).d_spec a)
  dcsupp a := L.support_conjugate C ((L.pair C).c_spec a)
  coeff a := L.coefficient c a.val
  functional := L.functional C b ν
  on_compact a K hs := by
    have hk := K.isCompact.of_isClosed_subset isClosed_closure hs
    rw [L.integral_eq C b hd hv a hk]
    have h : L.Derivative c a.val ((L.pair C).calculus.d a).val := (L.pair C).d_spec a
    exact hν.compare C K _ _ (L.top_continuous C b hd hv h) (L.vanishes b hs)
      (fun i _ hy => L.coord_spec C b hd i hy a.val)
  d_local a K hs := L.primitive ((L.pair C).d_spec a) K hs
  dc_local a K hs := L.primitiveC C b hd hr ((L.pair C).c_spec a) K hs

end PointFrames
end DivisorNeighborhoods.Kahler
