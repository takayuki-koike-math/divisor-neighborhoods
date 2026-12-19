module

public import Bridges.ClosedKahler
public import Bridges.ClosedFields
public import Bridges.Representation

/-!
# Construction of the Kähler model from ordinary geometric data

A real atlas for the open domain, its local inclusion maps, a closed
positive (1,1)-form and the local expression of its volume measure
suffice. No global differential algebra or integral is supplied.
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : E ≃ₗ[ℂ] (ι → ℂ)}
    {k : Background E M}

open MeasureTheory

namespace Domain
variable (U : Domain E c p) (hp : Continuous p) (hk : k.IsKahler)

include hp in
theorem scalar_closed {f : M → ℝ} (hf : Regular E p f) :
    ((U.frames C).pair C).Closed (value p f) (differential p f) (conjugate p f) (hessian p f) :=
  (U.frames C).closed_scalar C (f := f ∘ p) (g := fun x => diff E f (p x))
    (t := fun x => levi E f (p x)) (fun x => (hf x).real)
    (U.d_scalar C hp hf) (U.d_conjugate C hp hf)

include hp hk in
theorem background_closed :
    ((U.frames C).pair C).Closed (background k p) 0 0 0 :=
  (U.frames C).closed_two C (a := fun x => k.coeff (p x) (p x))
    (fun x => (k.pos (p x)).toReal11) (U.d_background C hp hk)

open Classical in
def liftFn (U : Domain E c p) (C : OrientedAtlasIntegral.OrientedCover c)
    (hp : Continuous p) (f : M → ℝ) : ((U.frames C).pair C).forms :=
  if h : Regular E p f then ⟨value p f,_,_,_,U.scalar_closed C hp h⟩ else 0

theorem lift_val {f : M → ℝ} (hf : Regular E p f) :
    (U.liftFn C hp f).val = value p f := by
  classical
  rw [liftFn,dite_eq_left hf]

theorem lift_d {f : M → ℝ} (hf : Regular E p f) :
    (((U.frames C).pair C).calculus.d (U.liftFn C hp f)).val = differential p f := by
  apply Forms.Pair.read_d
  rw [U.lift_val C hp hf]
  exact (U.scalar_closed C hp hf).main.dx

theorem lift_dc {f : M → ℝ} (hf : Regular E p f) :
    (((U.frames C).pair C).calculus.dc (U.liftFn C hp f)).val = conjugate p f := by
  apply Forms.Pair.read_c
  rw [U.lift_val C hp hf]
  exact (U.scalar_closed C hp hf).main.cy

theorem lift_ddc {f : M → ℝ} (hf : Regular E p f) :
    (((U.frames C).pair C).calculus.ddc (U.liftFn C hp f)).val = hessian p f := by
  apply Forms.Pair.read_d
  rw [U.lift_dc C hp hf]
  exact (U.scalar_closed C hp hf).second.dx

variable [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]

/-- The local volume convention depends only on the real dimension,
the background form and the real atlas. -/
def HasVolume (U : Domain E c p) (C : OrientedAtlasIntegral.OrientedCover c)
    (k : Background E M) (ν : Measure X) :=
  VolumeCharts c volume ν ((U.frames C).coefficient c (volumeField k p ((n+1)/2)))

omit [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] in
include hp hk in
theorem reference_closed (b : E ≃ₗ[ℂ] (ι → ℂ)) :
    (U.frames C).Derivative c (PointFrames.reference (coframes k b p)) 0 := by
  rw [reference_eq]
  exact U.d_volume C hp hk _

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [OpensMeasurableSpace X] [T2Space X]
    [SigmaCompactSpace X] [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] [IsFiniteMeasureOnCompacts ν] in
theorem reference_volume (b : E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hν : U.HasVolume C k ν) :
    VolumeCharts c volume ν ((U.frames C).coefficient c (PointFrames.reference (coframes k b p))) := by
  rw [reference_eq,show Fintype.card ι = (n+1)/2 by omega]
  exact hν

def atPoint {R : Type} [Ring R] (B : Subring (X → R)) (x : X) : B →+* R where
  toFun a := a.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- All fields of Model, including both Stokes rules and the normalized
reader, constructed from chart data. -/
def model (U : Domain E c p) (C : OrientedAtlasIntegral.OrientedCover c)
    (hp : Continuous p) (hk : k.IsKahler) (hd : 2 * Fintype.card ι = n+1)
    (hν : U.HasVolume C k ν) : Kahler.Model C p ν k b where
  B := ((U.frames C).pair C).forms
  D := ((U.frames C).pair C).calculus
  rep := (U.frames C).representation C (coframes k b p) hd (frame_real b)
    (U.reference_closed C hp hk b) (U.reference_volume C b hd hν)
  ev := atPoint ((U.frames C).pair C).forms
  faithful := fun h => Subtype.ext (funext h)
  supp _ := rfl
  lift := U.liftFn C hp
  even := by
    intro f hf
    apply Subtype.ext
    change grade X E (U.liftFn C hp f).val = (U.liftFn C hp f).val
    rw [U.lift_val C hp hf]
    exact grade_zero (fun x => scalar (f (p x) : ℂ))
  value hf x := congrFun (U.lift_val C hp hf) x
  d hf x := congrFun (U.lift_d C hp hf) x
  dc hf x := congrFun (U.lift_dc C hp hf) x
  ddc hf x := congrFun (U.lift_ddc C hp hf) x
  Ω := ⟨background k p,_,_,_,U.background_closed C hp hk⟩
  kahler _ := rfl
  d_closed := Subtype.ext (Forms.Pair.read_d _ (U.background_closed C hp hk).main.dx)
  dc_closed := Subtype.ext (Forms.Pair.read_c _ (U.background_closed C hp hk).main.cy)
  top := (U.frames C).top (coframes k b p)
  normal x := by
    have he := readTop_normal (k.frame b (p x)) ((U.frames C).pointBasis x) hd
    rw [vol,Background.frame_spec] at he
    exact he
  continuous a := Complex.continuous_re.comp
    ((U.frames C).top_continuous C (coframes k b p) hd (U.reference_closed C hp hk b)
      (a := a.val) (t := (((U.frames C).pair C).calculus.d a).val)
      (((U.frames C).pair C).d_spec a))
  integral a ha := (U.frames C).integral_eq (ν := ν) C (coframes k b p) hd (U.reference_closed C hp hk b) a ha

end Domain
end DivisorNeighborhoods.Kahler
