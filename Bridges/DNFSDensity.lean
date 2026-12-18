module

public import Bridges.DNFSForm
public import Bridges.MarkedFace

/-!
# Comparing the outward face coefficient with the tangential trace

The three factors multiplying the trace are positive. They are the
factorial, the normal eigenvalue and the coordinate coefficient of
the Kähler volume form.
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : E ≃ₗ[ℂ] (ι → ℂ)}
    {R : BoundaryDomainCharts c {x | u (p x) ≤ t}} {j : A} {i : Fin (n+1)}
    {y : Box n}
open Coefficients

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [ChartedSpace (Box n) X]
    [TopologicalSpace X] in
theorem normal_coefficient (k : Background E M) (hu : Regular E p u)
    (hn : 2 ≤ Fintype.card ι) {x : X} (hx : u (p x) ≤ t)
    (N : NormalAxis (k.frame b (p x)) (diff E u (p x))) :
    (differential (E := E) p u * test k p u (Fintype.card ι) t : X → Total E) x =
      ((N.factor * N.tangentTrace (levi E u (p x)) : ℝ) : ℂ) •
        volumeField k p (Fintype.card ι) x := by
  let : Ring (Total E) := inferInstance
  rw [Pi.mul_apply, test_eq k hx,primitive,Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,
    differential,conjugate,hessian,background,← mul_assoc,put_mul,
    volumeField,background,← k.frame_spec b (p x)]
  exact N.trace_identity hn (hu x).real

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem density_identity (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hu : Regular E p u) (hm : Marked c (u ∘ p) t R) (hi : R.kind j = .boundary i)
    (hy : y ∈ (c j).target) (hy0 : y i = 0) (hn : 2 ≤ Fintype.card ι)
    (N : NormalAxis (k.frame b (p ((c j).symm y))) (diff E u (p ((c j).symm y)))) :
    face (c j) ((U.frames C).component n (test k p u (Fintype.card ι) t)) i y =
      N.factor * N.tangentTrace (levi E u (p ((c j).symm y))) *
        (topIn p c (volumeField k p (Fintype.card ι)) j y).re := by
  have hx := marked_value hm hi hy
  rw [hy0,sub_zero] at hx
  rw [wedge_face U C hp hu hm hi hy,topIn,normal_coefficient k hu hn hx.le N,
    map_smul,map_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem density_sign (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hu : Regular E p u) (hm : Marked c (u ∘ p) t R)
    (hpos : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hr : ∀ x, u (p x) = t → diff E u (p x) ≠ 0)
    (b : E ≃ₗ[ℂ] (ι → ℂ)) (hn : 2 ≤ Fintype.card ι)
    (hv : ∀ j y, y ∈ (c j).target → 0 < (topIn p c (volumeField k p (Fintype.card ι)) j y).re)
    (hi : R.kind j = .boundary i) (hy : y ∈ (c j).target) (hy0 : y i = 0) :
    let d := face (c j) ((U.frames C).component n (test k p u (Fintype.card ι) t)) i y
    0 ≤ d ∧ (d = 0 → TangentialZero E u (p ((c j).symm y))) := by
  have hx := marked_value hm hi hy
  rw [hy0,sub_zero] at hx
  obtain ⟨N⟩ := NormalAxis.exists_axis (k.frame b _) hn (hr _ hx)
  have hvol := hv _ _ hy
  dsimp only
  rw [density_identity U C hp hu hm hi hy hy0 hn N]
  refine ⟨mul_nonneg (mul_nonneg N.factor_pos.le (N.trace_nonneg (hpos _))) hvol.le,?_⟩
  intro he
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hvol.ne')).resolve_left N.factor_pos.ne'
  exact N.trace_null (hu _).real (hpos _) hz

end DivisorNeighborhoods.Kahler.Boundary
