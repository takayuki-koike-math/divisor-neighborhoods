module

public import ANNS.ChapterI.BoundaryDomainStokes
public import DivisorNeighborhoods.Obstruction

/-!
# Stokes in Sections 2 and 4 of v7

Use ANNS integration in oriented charts. The remaining identifications are
pointwise formulas for the top coefficients, smoothness and support, and the
conversion from coordinate integrals to the spectral/measure normalizations.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory TopologicalSpace ANNS
open scoped ContDiff Manifold ENNReal
open BoxFormStokes OrientedAtlasIntegral ManifoldExteriorDerivative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace DivisorNeighborhoods.Atlas

variable {n : ℕ} {M J : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    {c : J → OpenPartialHomeomorph M (Model n)}
    [IsManifold 𝓘(ℝ, Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A smooth penultimate-degree form supported on a compact set.
For complex dimension m the real dimension n+1 is 2m. -/
structure TestForm (c : J → OpenPartialHomeomorph M (Model n)) (K : Compacts M) where
  form : Section (E := Model n) (M := M) n
  smooth : ∀ i, ContDiffOn ℝ ∞ (coordinate (c i) form) (c i).target
  supported : ∀ x ∉ K, form x = 0

variable {K : Compacts M} {Ω : Set M}

section Compact

variable {B : Type*} [Ring B] {D : Forms.Calculus B} {C : OrientedCover c}

/-- Read the total form algebra in ANNS coordinates. For dᶜ the primitive is
the complex-structure transform in degree 2m-1 with its normalization included.
The functional is prescribed on compact supports. Coordinates only
need to agree on chart targets, as in the ANNS integral. -/
structure Representation (D : Forms.Calculus B) (C : OrientedCover c) where
  support : B → Set M
  closed : ∀ a, IsClosed (support a)
  product : ∀ a b, support (a * b) ⊆ support b
  dsupp : ∀ a, support (D.d a) ⊆ support a
  dcsupp : ∀ a, support (D.dc a) ⊆ support a
  coeff : B → J → Model n → ℂ
  functional : B →+ ℝ
  on_compact : ∀ a (K : Compacts M), support a ⊆ K →
    functional a = (OrientedAtlasIntegral.integral c volume C K (coeff a)).re
  d_local : ∀ a (K : Compacts M), support a ⊆ K →
    ∃ η : TestForm c K, ∀ i y, y ∈ (c i).target → coeff (D.d a) i y = derivativeCoefficients c η.form i y
  dc_local : ∀ a (K : Compacts M), support a ⊆ K →
    ∃ η : TestForm c K, ∀ i y, y ∈ (c i).target → coeff (D.dc a) i y = derivativeCoefficients c η.form i y

namespace Representation
variable (P : Representation D C)

/-- One ANNS Stokes theorem suffices for both differentials. -/
theorem zero_of_local_primitive {a : B} (h : P.support a ⊆ K)
    (η : TestForm c K)
    (he : ∀ i y, y ∈ (c i).target → P.coeff a i y = derivativeCoefficients c η.form i y) :
    P.functional a = 0 := by
  have heq := OrientedAtlasIntegral.integral_congr_ae c volume C K (P.coeff a)
    (derivativeCoefficients c η.form) (by
      intro i
      filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with y hy
      exact he i y hy)
  rw [P.on_compact a K h, heq, manifold_compact_stokes c C K η.form η.smooth η.supported]
  rfl

def integration : Forms.Integration D where
  integral := P.functional
  compact b := IsCompact (P.support b)
  mul_left a {b} hb := hb.of_isClosed_subset (P.closed _) (P.product a b)
  derivative {b} hb := hb.of_isClosed_subset (P.closed _) (P.dsupp b)
  stokes {a} ha := by
    let L : Compacts M := ⟨P.support a, ha⟩
    obtain ⟨η, hη⟩ := P.d_local a L Subset.rfl
    exact P.zero_of_local_primitive (K := L) (P.dsupp a) η hη
  stokesC {a} ha := by
    let L : Compacts M := ⟨P.support a, ha⟩
    obtain ⟨η, hη⟩ := P.dc_local a L Subset.rfl
    exact P.zero_of_local_primitive (K := L) (P.dcsupp a) η hη

/-- Only the product aT has to be compactly supported. -/
theorem transfer {u a T : B} (hu : D.parity u = u)
    (hs : IsCompact (P.support (a * T))) (hd : D.d T = 0) (hc : D.dc T = 0) :
    P.functional (D.ddc u * (a * T)) = P.functional (u * (D.ddc a * T)) :=
  P.integration.transfer hu hs hd hc

end Representation
end Compact

section Region

variable (R : BoundaryDomainCharts c Ω) (C : OrientedCover c) (η : TestForm c K)

/-- Smooth-domain estimate (2.4). The bulk identification and Levi sign are
independent of the divergence theorem. -/
theorem smooth_estimate {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →ₗ[ℝ] F) (H : E) (lap : F)
    (htrace : lap = (4 * Real.pi) • T H)
    (hbulk : Trace.square T H =
      (R.toRegionCharts.integral volume C K (derivativeCoefficients c η.form)).re)
    (hlevi : 0 ≤ (R.boundaryIntegral C K η.form).re) :
    ‖H‖ ^ 2 ≤ ‖lap‖ ^ 2 / (4 * Real.pi) ^ 2 := by
  rw [R.stokes C K η.form η.smooth η.supported] at hbulk
  exact Trace.smooth_estimate T H lap htrace _ hbulk hlevi

/-- Corollary 4.3. The oriented boundary and the bulk are identified
independently. The equality between them is the ANNS boundary theorem. -/
theorem tangential_zero [MeasurableSpace M] [OpensMeasurableSpace M]
    {ν : Measure M} {ι : Type*} [Fintype ι] [DecidableEq ι] {L : M → ι → ℝ}
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {σ : Measure Y} [Measure.IsOpenPosMeasure σ] {κ : Type*} [Fintype κ]
    (e : Y → κ → ℝ) (w : Y → ℝ) (he : ∀ y i, 0 ≤ e y i) (hw : ∀ y, 0 < w y)
    (hct : Continuous (fun y => ENNReal.ofReal (w y * ∑ i, e y i)))
    (hc : Continuous (Growth.density ∘ L)) {μ : ℕ} {b : ℝ} (hg : b + 1 < (μ : ℝ))
    (hest : Growth.HasEstimates ν L μ b) (u : M → ℝ) (t : ℝ)
    (hbulk : (∫⁻ x in {p | u p < t}, Growth.density (L x) ∂ν) =
      ENNReal.ofReal (R.toRegionCharts.integral volume C K
        (derivativeCoefficients c η.form)).re)
    (hboundary : (∫⁻ y, ENNReal.ofReal (w y * ∑ i, e y i) ∂σ) =
      ENNReal.ofReal (R.boundaryIntegral C K η.form).re) :
    ∀ y i, e y i = 0 := by
  rw [R.stokes C K η.form η.smooth η.supported] at hbulk
  exact Growth.tangential_zero e w he hw hct hc hg hest u t (hboundary.trans hbulk.symm)

end Region
end DivisorNeighborhoods.Atlas
