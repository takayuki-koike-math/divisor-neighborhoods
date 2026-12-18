module

public import Bridges.FunctionForms
public import Bridges.FrameTop

/-!
# A smooth closed positive (1,1)-form and its volume in real charts

The Kähler hypotheses are imposed in the original complex atlas. Both
the scalar and volume computations use the same point frames.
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

open ANNS.BoxFormStokes
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {j : ℕ}


variable {k : Background E M}

structure Background.IsKahler (k : Background E M) : Prop where
  smooth : ∀ z, ContDiffAt ℝ ∞ (k.coeff z ∘ (chartAt E z).symm) (chartAt E z z)
  closed : ∀ z, extDeriv (k.coeff z ∘ (chartAt E z).symm) (chartAt E z z) = 0

def background (k : Background E M) (p : X → M) : X → Total E :=
  fun x => put (k.coeff (p x) (p x))

def volumeField (k : Background E M) (p : X → M) (m : ℕ) : X → Total E :=
  fun x => divided (background k p x) m

theorem closed_pow {R : Type} [Ring R] {e : R →+* R} (D : Forms.Rule e)
    {a : R} (ha : D.graph a 0) (m : ℕ) : D.graph (a ^ m) 0 := by
  induction m with
  | zero => rw [pow_zero]; exact D.one
  | succ m ih => rw [pow_succ]; simpa only [zero_mul,mul_zero,add_zero] using D.mul ih ha

namespace Domain
variable (U : Domain E c p)

theorem d_background (hp : Continuous p) (hk : k.IsKahler) :
    (U.frames C).Derivative c (background k p) 0 := by
  let a : M → E → Piece E 2 := fun z => k.coeff z ∘ (chartAt E z).symm
  have ha (z : M) : center a z = k.coeff z z := by
    simp [center,a,(chartAt E z).left_inv (mem_chart_source E z)]
  have he : background k p = field p a := funext fun x => congrArg put (ha (p x)).symm
  have hd : (U.frames C).Derivative c (field p a) (put ∘ (fun _ => (0 : Piece E 3))) := by
    apply U.chart_derivative C hp
    · intro x z hz
      rw [ha]
      simpa only [a,Function.comp_apply,(chartAt E z).left_inv hz] using k.transport (p x) z hz
    · exact fun x => hk.smooth _
    · exact fun x => hk.closed _
  rw [he]
  rw [show (put ∘ (fun _ : X => (0 : Piece E 3))) = 0 by funext x; exact map_zero _] at hd
  exact hd

theorem d_volume (hp : Continuous p) (hk : k.IsKahler) (m : ℕ) :
    (U.frames C).Derivative c (volumeField k p m) 0 := by
  have hd : (U.frames C).Derivative c (background k p ^ m) 0 :=
    closed_pow ((U.frames C).rule C) (U.d_background C hp hk) m
  have he : volumeField k p m = ((m.factorial : ℂ)⁻¹) • (background k p ^ m) := by
    funext x
    rw [volumeField,divided,Pi.smul_apply,Pi.pow_apply]
  rw [he]
  simpa using (U.frames C).smul hd ((m.factorial : ℂ)⁻¹)

end Domain

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

def coframes (k : Background E M) (b : E ≃ₗ[ℂ] (ι → ℂ)) (p : X → M) :=
  fun x => k.frame b (p x)

omit [IsManifold 𝓘(ℂ,E) ∞ M] [TopologicalSpace X] [FiniteDimensional ℂ E] in
theorem frame_real (x : X) : Real11 (omega (coframes k b p x)) := by
  rw [coframes,Background.frame_spec]
  exact (k.pos _).toReal11

omit [IsManifold 𝓘(ℂ,E) ∞ M] [TopologicalSpace X] [FiniteDimensional ℂ E] in
theorem reference_eq (k : Background E M) (p : X → M) :
    PointFrames.reference (coframes k b p) = volumeField k p (Fintype.card ι) := by
  funext x
  rw [PointFrames.reference,coframes,vol,Background.frame_spec]
  rfl

end DivisorNeighborhoods.Kahler
