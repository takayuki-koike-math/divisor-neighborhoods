module

public import Bridges.Pointwise
public import Bridges.KahlerMetric
public import Bridges.TruncatedLevi
public import Bridges.MetricLemma

/-!
# Change of chart for the two unitary bases of §4

The reference coframe at a point is constructed from the Kähler form in
the chart centered there. The same two eigenbases can be used in every
nearby chart via the holomorphic transition derivative. Only the form
itself, not the coframe, needs to depend continuously on the base point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Gluing Filter Set Complex Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {E M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [Fintype ι] [DecidableEq ι]

def localFn (E : Type) [TopologicalSpace E] [ChartedSpace E M] (f : M → ℝ) (z : M) :=
  f ∘ (chartAt E z).symm

def SmoothAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : M → ℝ) (z : M) : Prop :=
  ContDiffAt ℝ ∞ (localFn E f z) (chartAt E z z)

def diff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : M → ℝ) (z : M) := fderiv ℝ (localFn E f z) (chartAt E z z)

def levi (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] (f : M → ℝ) (z : M) :=
  Connection.ddc (localFn E f z) (chartAt E z z)

def change (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (z y : M) := fderiv ℝ (chartAt E y ∘ (chartAt E z).symm) (chartAt E z z)

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
@[simp] theorem localFn_center (f : M → ℝ) (z : M) :
    localFn E f z (chartAt E z z) = f z := by
  simp [localFn, (chartAt E z).left_inv (mem_chart_source E z)]

section Scalars
omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {f : M → ℝ} {z : M} {φ : ℝ → ℝ}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem SmoothAt.comp (hf : SmoothAt E f z) (hφ : ContDiff ℝ ∞ φ) :
    SmoothAt E (φ ∘ f) z := hφ.contDiffAt.comp _ hf

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem SmoothAt.diff_comp (hf : SmoothAt E f z) (hφ : ContDiff ℝ ∞ φ) :
    diff E (φ ∘ f) z = deriv φ (f z) • diff E f z := by
  have he := chain₁ hφ ((show ContDiffAt ℝ ∞ (localFn E f z) (chartAt E z z) from hf).differentiableAt
    (by simp))
  rw [localFn_center] at he
  exact he

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem SmoothAt.two (hf : SmoothAt E f z) :
    ContDiffAt ℝ 2 (localFn E f z) (chartAt E z z) :=
  ContDiffAt.of_le hf (by simp)

theorem SmoothAt.real (hf : SmoothAt E f z) : Real11 (levi E f z) := ddc_real hf.two

theorem SmoothAt.truncate_real (hf : SmoothAt E f z) (c : ℝ) :
    Real11 (levi E (Cutoff.truncate c ∘ f) z) := (hf.comp (Cutoff.smooth_truncate c)).real

theorem SmoothAt.truncate_pos (hf : SmoothAt E f z)
    (hp : ∀ v, 0 ≤ thetaEntry (levi E f z) v) (c : ℝ) (v : E) :
    0 ≤ thetaEntry (levi E (Cutoff.truncate c ∘ f) z) v := truncate_semipos hf.two hp v

theorem SmoothAt.truncate_eq (hf : SmoothAt E f z) {c : ℝ} (hc : c+1 < f z) :
    levi E (Cutoff.truncate c ∘ f) z = levi E f z :=
  truncate_affine hf.two (by rwa [(chartAt E z).left_inv (mem_chart_source E z)])

theorem SmoothAt.truncate_off (hf : SmoothAt E f z) {c : ℝ} (hc : f z < c) :
    levi E (Cutoff.truncate c ∘ f) z = 0 :=
  truncate_zero hf.two (by rwa [(chartAt E z).left_inv (mem_chart_source E z)])

end Scalars

/-- The positive local (1,1)-forms in the Kähler atlas. The differential
closedness of their global representative is used in the transfer. -/
structure Background (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] where
  coeff : M → M → Piece E 2
  pos : ∀ z, Positive (coeff z z)
  cont : ∀ y, ContinuousAt (coeff y) y
  transport : ∀ z y, z ∈ (chartAt E y).source →
    coeff z z = (coeff y z).compContinuousLinearMap (change E z y)

namespace Background

variable (k : Background E M) (b : E ≃ₗ[ℂ] (ι → ℂ))
def frame (z : M) := (k.pos z).unitary b

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem frame_spec (z : M) : omega (k.frame b z) = k.coeff z z := (k.pos z).unitary_spec b

def length (y : M) : Length E y := chartLength (k.coeff y) (k.cont y) (k.pos y)

omit [FiniteDimensional ℝ E] in
theorem change_I {z y : M} (hy : z ∈ (chartAt E y).source) (v : E) :
    change E z y (I • v) = I • change E z y v := by
  have hf := (analytic_change (mem_chart_source E z) hy).differentiableAt
  rw [change, (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (chartAt E y ∘ (chartAt E z).symm) (chartAt E z z)) I v

omit [FiniteDimensional ℝ E] in
theorem line_transport {z y : M} (hy : z ∈ (chartAt E y).source) (a d : Piece E 2)
    (h : a = d.compContinuousLinearMap (change E z y)) (v : E) :
    thetaEntry a v = thetaEntry d (change E z y v) := by
  have he : change E z y ∘ ![v,I • v] = ![change E z y v,I • change E z y v] := by
    funext i; fin_cases i
    · rfl
    · exact change_I hy v
  rw [thetaEntry,h,ContinuousAlternatingMap.compContinuousLinearMap_apply,he]; rfl

theorem unit_bound {z y : M} (hy : z ∈ (chartAt E y).source)
    (v : E) (hv : lengthSq (k.frame b z) v = 1) :
    (k.length y).size z (change E z y v) ≤ 1 := by
  change Real.sqrt (thetaEntry (k.coeff y z) (change E z y v)) ≤ 1
  rw [← line_transport hy _ _ (k.transport z y hy), ← k.frame_spec b z]
  change Real.sqrt (lengthSq (k.frame b z) v) ≤ 1
  rw [hv,Real.sqrt_one]

end Background

section Weight
variable {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {g : ContinuousMetric F V} {y z : M}

def potential (g : ContinuousMetric F V) (σ : ∀ y, V y) := Metric.logWeight g σ id

omit [FiniteDimensional ℝ E] in
theorem change_weight (hy : z ∈ (chartAt E y).source)
    (hf : ContDiffAt ℝ 2 (ψ E g σ y) (chartAt E y z)) :
    (∀ v, thetaEntry (levi E (potential g σ) z) v =
        thetaEntry (T E g σ y z) (change E z y v)) ∧
    (∀ v, gradEntry (diff E (potential g σ) z) v =
        gradEntry (G E g σ y z) (change E z y v)) := by
  let φ := chartAt E y ∘ (chartAt E z).symm
  let x := chartAt E z z
  have h := mem_chart_source E z
  have he : φ x = chartAt E y z := by simp [φ,x,(chartAt E z).left_inv h]
  have ht : AnalyticAt ℂ φ x := analytic_change h hy
  have hs : ContDiffAt ℝ 2 (ψ E g σ y) (φ x) := he.symm ▸ hf
  have heq : localFn E (potential g σ) z =ᶠ[𝓝 x] ψ E g σ y ∘ φ := ψ_change g σ h hy
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  constructor
  · apply Background.line_transport hy
    change Connection.ddc (localFn E (potential g σ) z) x = _
    rw [Connection.ddc_congr heq,Connection.ddc_pullback ht hs,he]
    rfl
  · intro v
    have hh : diff E (potential g σ) z = (G E g σ y z).comp (change E z y) := by
      change fderiv ℝ (localFn E (potential g σ) z) x = _
      rw [heq.fderiv_eq,fderiv_comp x (hs.differentiableAt (by simp))
        ht.restrictScalars.differentiableAt,he]
      rfl
    rw [gradEntry,gradEntry,hh,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      Background.change_I hy]

end Weight
end DivisorNeighborhoods.Kahler
