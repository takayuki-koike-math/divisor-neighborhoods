module

public import Bridges.Model

/-!
# Derived calculus rules for the cutoffs

The only product rules used here are those of the global calculus.
The chain rules come from chart derivatives and faithfulness. The
commutations and the square-zero relations come from ANNS alternation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Forms Transfer Filter Set MeasureTheory Gluing
open Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {E M X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [Fintype ι]
    [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model n) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {A : Type} {c : A → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model n)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : X → M} {ν : Measure X} {k : Background E M} {b : E ≃ₗ[ℂ] (ι → ℂ)}

section Regularity

omit [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X] in
theorem Regular.comp {f : M → ℝ} {φ : ℝ → ℝ} (hf : Regular E p f) (hφ : ContDiff ℝ ∞ φ) :
    Regular E p (φ ∘ f) := fun x => (hf x).comp hφ

omit [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem first_smul (r : ℝ) (g : E →L[ℝ] ℝ) :
    first (r • g) = (r : ℂ) • first g := by
  apply ContinuousAlternatingMap.ext
  intro v
  change ((r * g (v 0) : ℝ) : ℂ) = (r : ℂ) * (g (v 0) : ℂ)
  rw [Complex.ofReal_mul]

omit [FiniteDimensional ℝ E] in
theorem dc_smul (r : ℝ) (g : E →L[ℝ] ℝ) :
    conjugateDiff (r • g) = (r : ℂ) • conjugateDiff g := by
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ r (conjugateDiff g)).symm

theorem deriv_smooth {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp h).2

theorem kappa_smooth {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (Mass.kappa χ) :=
  (hc.comp (contDiff_const.sub contDiff_id)).sub (hc.comp (contDiff_const.sub contDiff_id))

def inside (φ : ℝ → ℝ) (s : ℝ) (t : ℝ) := φ (s - t)
def outside (φ : ℝ → ℝ) (s : ℝ) (t : ℝ) := φ (t - s)

variable {φ : ℝ → ℝ}

theorem smooth_inside (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ContDiff ℝ ∞ (inside φ s) := hφ.comp (contDiff_const.sub contDiff_id)

theorem smooth_outside (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ContDiff ℝ ∞ (outside φ s) := hφ.comp (contDiff_id.sub contDiff_const)

theorem deriv_inside (hφ : ContDiff ℝ ∞ φ) (s t : ℝ) :
    deriv (inside φ s) t = -(inside (deriv φ) s t) := by
  have hf : HasDerivAt (fun z => s - z) (-1) t := (hasDerivAt_id' t).const_sub s
  unfold inside
  simpa [Function.comp_def] using
    ((hφ.differentiable (by simp) _).hasDerivAt.comp t hf).deriv

theorem deriv_outside (hφ : ContDiff ℝ ∞ φ) (s t : ℝ) :
    deriv (outside φ s) t = outside (deriv φ) s t := by
  have hf : HasDerivAt (fun z => z - s) 1 t := (hasDerivAt_id' t).sub_const s
  unfold outside
  simpa [Function.comp_def] using
    ((hφ.differentiable (by simp) _).hasDerivAt.comp t hf).deriv

end Regularity

namespace Model
variable (m : Model C p ν k b) {f h : M → ℝ} {φ : ℝ → ℝ}

theorem d_comp (hf : Regular E p f) (hφ : ContDiff ℝ ∞ φ) :
    m.D.d (m.lift (φ ∘ f)) = m.lift (deriv φ ∘ f) * m.D.d (m.lift f) := by
  apply m.faithful
  intro x
  rw [m.d (hf.comp hφ), map_mul, m.value (hf.comp (deriv_smooth hφ)), m.d hf,
    (hf x).diff_comp hφ,first_smul,map_smul,put_scalar,← Algebra.smul_def]
  rfl

theorem dc_comp (hf : Regular E p f) (hφ : ContDiff ℝ ∞ φ) :
    m.D.dc (m.lift (φ ∘ f)) = m.lift (deriv φ ∘ f) * m.D.dc (m.lift f) := by
  apply m.faithful
  intro x
  rw [m.dc (hf.comp hφ), map_mul, m.value (hf.comp (deriv_smooth hφ)), m.dc hf,
    (hf x).diff_comp hφ,dc_smul,map_smul,put_scalar,← Algebra.smul_def]
  rfl

theorem lift_inside (hf : Regular E p f) (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    m.lift (deriv (inside φ s) ∘ f) = -m.lift (inside (deriv φ) s ∘ f) := by
  apply m.faithful
  intro x
  rw [map_neg,m.value (hf.comp (deriv_smooth (smooth_inside hφ s))),
    m.value (hf.comp (smooth_inside (deriv_smooth hφ) s)),Function.comp_apply,
    deriv_inside hφ,Complex.ofReal_neg,← map_neg]
  rfl

theorem lift_outside (hφ : ContDiff ℝ ∞ φ) (f : M → ℝ) (s : ℝ) :
    m.lift (deriv (outside φ s) ∘ f) = m.lift (outside (deriv φ) s ∘ f) := by
  rw [show deriv (outside φ s) = outside (deriv φ) s from funext (deriv_outside hφ s)]

theorem power_closed (n : ℕ) : m.D.d (m.Ω ^ n) = 0 ∧ m.D.dc (m.Ω ^ n) = 0 := by
  induction n with
  | zero =>
    have hd := m.D.d_mul 1 1
    have hc := m.D.dc_mul 1 1
    simp only [one_mul,map_one,mul_one] at hd hc
    rw [pow_zero]
    exact ⟨add_left_cancel (hd.symm.trans (add_zero _).symm),
      add_left_cancel (hc.symm.trans (add_zero _).symm)⟩
  | succ n ih =>
    rw [pow_succ,m.D.d_mul,m.D.dc_mul,m.d_closed,m.dc_closed,ih.1,ih.2,
      zero_mul,mul_zero,zero_add]
    exact ⟨rfl,rfl⟩

theorem radial (hf : Regular E p f) (x : X) :
    m.ev x (m.D.d (m.lift f) * m.D.dc (m.lift f)) =
      put (radialForm (diff E f (p x))) := by
  rw [map_mul,m.d hf,m.dc hf,put_mul]
  rfl

theorem anti (hf : Regular E p f) :
    m.D.dc (m.lift f) * m.D.d (m.lift f) = -(m.D.d (m.lift f) * m.D.dc (m.lift f)) := by
  apply m.faithful
  intro x
  rw [map_neg,map_mul,map_mul,m.d hf,m.dc hf,one_swap]

theorem square_zero (hf : Regular E p f) :
    m.D.dc (m.lift f) * m.D.dc (m.lift f) = 0 := by
  apply m.faithful
  intro x
  rw [map_mul,m.dc hf,one_sq,map_zero]

theorem commute_dc (hf : Regular E p f) :
    m.D.ddc (m.lift f) * m.D.dc (m.lift f) = m.D.dc (m.lift f) * m.D.ddc (m.lift f) := by
  apply m.faithful
  intro x
  rw [map_mul,map_mul,m.ddc hf,m.dc hf]
  exact (two_commute _ _).eq

theorem commute_radial (hh : Regular E p h) (hf : Regular E p f) :
    m.D.ddc (m.lift h) * (m.D.d (m.lift f) * m.D.dc (m.lift f)) =
      (m.D.d (m.lift f) * m.D.dc (m.lift f)) * m.D.ddc (m.lift h) := by
  apply m.faithful
  intro x
  rw [map_mul,map_mul (m.ev x) (_ * _),m.ddc hh,m.radial hf]
  exact (two_commute _ _).eq

end Model
end DivisorNeighborhoods.Kahler
