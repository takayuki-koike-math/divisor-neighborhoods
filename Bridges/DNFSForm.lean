module

public import Bridges.BoundaryTrace
public import Bridges.FaceExterior
public import Bridges.Realization

/-!
# A compactly supported primitive for the boundary calculation

Multiply dᶜu ∧ ddᶜu ∧ ω^(m−2) by a smooth cutoff in u that is one
on a neighborhood of the sublevel and zero above t+2. This leaves
both sides of Stokes' identity unchanged on the closed sublevel.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Exterior OrientedAtlasIntegral
local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m n : ℕ} [TopologicalSpace X] [ChartedSpace (Box n) X]
    {c : A → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M} {u : M → ℝ} {t : ℝ}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] {k : Background E M}

def cap (t r : ℝ) := Real.smoothTransition (t+2-r)

theorem cap_smooth (t : ℝ) : ContDiff ℝ ∞ (cap t) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cap_one {r : ℝ} (hr : r ≤ t) : cap t r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cap_zero {r : ℝ} (hr : t+2 ≤ r) : cap t r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cap_deriv {r : ℝ} (hr : r ≤ t) : deriv (cap t) r = 0 := by
  have he : cap t =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
    filter_upwards [gt_mem_nhds (show r < t+1 by linarith)] with x hx
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [he.deriv_eq]
  simp

def primitive (k : Background E M) (p : X → M) (u : M → ℝ) (m : ℕ) :=
  conjugate p u * (hessian p u * background k p ^ (m-2))

def bulk (k : Background E M) (p : X → M) (u : M → ℝ) (m : ℕ) :=
  hessian p u * (hessian p u * background k p ^ (m-2))

def test (k : Background E M) (p : X → M) (u : M → ℝ) (m : ℕ) (t : ℝ) :=
  value p (cap t ∘ u) * primitive k p u m

def testD (k : Background E M) (p : X → M) (u : M → ℝ) (m : ℕ) (t : ℝ) :=
  differential p (cap t ∘ u) * primitive k p u m + value p (cap t ∘ u) * bulk k p u m

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [ChartedSpace (Box n) X] [TopologicalSpace X] in
theorem test_eq (k : Background E M) {x : X} (hx : u (p x) ≤ t) :
    test k p u m t x = primitive k p u m x := by
  let : Ring (Total E) := inferInstance
  rw [test,Pi.mul_apply,value,Function.comp_apply,cap_one hx,Complex.ofReal_one,put_scalar,
    map_one,one_mul]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [ChartedSpace (Box n) X] [TopologicalSpace X] in
theorem testD_eq (k : Background E M) (hu : Regular E p u) {x : X} (hx : u (p x) ≤ t) :
    testD k p u m t x = bulk k p u m x := by
  let : Ring (Total E) := inferInstance
  have he : differential p (cap t ∘ u) x = (0 : Total E) := by
    rw [differential,(hu x).diff_comp (cap_smooth t),cap_deriv hx,zero_smul,
      show first (0 : E →L[ℝ] ℝ) = 0 from rfl,map_zero]
  rw [testD,Pi.add_apply,Pi.mul_apply,he,zero_mul,zero_add,Pi.mul_apply,value,
    Function.comp_apply,cap_one hx,Complex.ofReal_one,put_scalar,map_one,one_mul]

theorem test_derivative (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hk : k.IsKahler) (hu : Regular E p u) (m : ℕ) (t : ℝ) :
    (U.frames C).Derivative c (test k p u m t) (testD k p u m t) := by
  let : Ring (Total E) := inferInstance
  let D := (U.frames C).rule C
  have hθ : D.graph (hessian p u) 0 := (U.scalar_closed C hp hu).mixed.dx
  have hω : D.graph (background k p ^ (m-2)) 0 :=
    closed_pow D (U.d_background C hp hk) _
  have hW : D.graph (hessian p u * background k p ^ (m-2)) 0 := by
    simpa only [zero_mul,mul_zero,zero_add] using D.mul hθ hω
  have hpri : D.graph (primitive k p u m) (bulk k p u m) := by
    have h' := D.mul (U.d_conjugate C hp hu) hW
    simp only [mul_zero,add_zero] at h'
    exact h'
  have hh := D.mul (U.d_scalar C hp (hu.comp (cap_smooth t))) hpri
  have he : grade X E (value p (cap t ∘ u)) = value p (cap t ∘ u) :=
    grade_zero (fun x => scalar (cap t (u (p x)) : ℂ))
  rw [he] at hh
  exact hh

end DivisorNeighborhoods.Kahler.Boundary
