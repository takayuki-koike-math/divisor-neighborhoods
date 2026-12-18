module

public import Bridges.LineBundle

/-!
# A smooth Hermitian reference metric from the local coefficients

Construct the fiber inner product in the coordinate selected by the
bundle core. On each fixed frame the expression agrees with the smooth
coefficient times the standard inner product. This gives continuity in
the topology of the bundle, as required by ANNS.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}

open Bundle
open scoped Bundle
variable (cover : ∀ x : M, ∃ i, x ∈ W i)

open ANNS.HermitianMetric
open scoped ComplexConjugate
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Squared norms of the local holomorphic frames of a line bundle. -/
structure Reference (L : Flat.LineCocycle (E := E) W) where
  r : J → M → ℝ
  pos : ∀ i x, x ∈ W i → 0 < r i x
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ (r i) (W i)
  change : ∀ i j x, x ∈ W i ∩ W j → r j x = r i x * ‖L.g i j x‖ ^ 2

namespace Reference

@[instance_reducible] def lineInner (a : ℝ) (ha : 0 < a) : InnerProductSpace.Core ℂ ℂ where
  inner v w := (a : ℂ) * inner ℂ v w
  conj_inner_symm v w := by
    change conj ((a : ℂ) * inner ℂ w v) = _
    rw [map_mul,Complex.conj_ofReal,inner_conj_symm]
  re_inner_nonneg v := by
    change 0 ≤ ((a : ℂ) * inner ℂ v v).re
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg ha.le (inner_self_nonneg (𝕜 := ℂ))
  add_left v w t := by rw [inner_add_left,mul_add]
  smul_left v w r := by rw [inner_smul_left,mul_left_comm]
  definite v hv := inner_self_eq_zero.mp
    ((mul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne'))

variable (H : Reference L)

@[instance_reducible] def core (H : Reference L) (cover : ∀ x : M, ∃ i, x ∈ W i) (x : M) :
    InnerProductSpace.Core ℂ (L.Fiber cover x) :=
  lineInner (H.r (cover x).choose x) (H.pos _ _ (cover x).choose_spec)

section
omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E]

theorem in_frame (y x : M) (hx : x ∈ W (cover y).choose) (v w : L.Fiber cover x) :
    (H.core cover x).inner v w =
      (H.r (cover y).choose x : ℂ) * localForm ℂ (L.Fiber cover) y x v w := by
  let i := (cover y).choose
  let j := (cover x).choose
  have hx' : x ∈ (trivializationAt ℂ (L.Fiber cover) y).baseSet := hx
  rw [localForm,(trivializationAt ℂ (L.Fiber cover) y).coe_linearMapAt_of_mem (R := ℂ) hx']
  change (H.r j x : ℂ) * inner ℂ (show ℂ from v) (show ℂ from w) =
    (H.r i x : ℂ) * inner ℂ (L.g i j x * (show ℂ from v)) (L.g i j x * (show ℂ from w))
  rw [H.change i j x ⟨hx,(cover x).choose_spec⟩,Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  ring

theorem continuous_inner : Continuous
    (fun z : TotalSpace (ℂ × ℂ) ((L.Fiber cover) ×ᵇ (L.Fiber cover)) =>
      (H.core cover z.proj).inner z.snd.1 z.snd.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let y := z.proj
  let i := (cover y).choose
  have hy : y ∈ W i := (cover y).choose_spec
  have ho := (L.isOpen i).mem_nhds hy
  have hp := FiberBundle.continuous_proj (ℂ × ℂ) ((L.Fiber cover) ×ᵇ (L.Fiber cover))
  have hs := hp.continuousAt (x := z) |>.preimage_mem_nhds ho
  have hc := (localForm_continuousOn ℂ (L.Fiber cover) y).continuousAt (x := z) hs
  have hr := Complex.continuous_ofReal.continuousAt.comp
    (((H.smooth i).continuousOn.continuousAt ho).comp (x := z) hp.continuousAt)
  apply (hr.mul hc).congr_of_eventuallyEq
  filter_upwards [hs] with u hu
  exact H.in_frame cover y u.proj hu _ _

end

def metric (H : Reference L) (cover : ∀ x : M, ∃ i, x ∈ W i) :
    ContinuousMetric ℂ (L.Fiber cover) :=
  ⟨H.core cover,H.continuous_inner cover⟩

def radius (H : Reference L) (cover : ∀ x : M, ∃ i, x ∈ W i) (D : Equations Y L) (x : M) : ℝ :=
  (H.metric cover).metricNorm x (D.sectionD cover x)

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
theorem radius_sq (D : Equations Y L) {i : J} (hx : x ∈ W i) :
    H.radius cover D x ^ 2 = H.r i x * ‖D.w i x‖ ^ 2 := by
  let j := (cover x).choose
  have hj : x ∈ W j := (cover x).choose_spec
  rw [radius,ContinuousMetric.metricNorm_sq]
  change ((H.r j x : ℂ) * inner ℂ (D.w j x) (D.w j x)).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change H.r j x * RCLike.re (inner ℂ (D.w j x) (D.w j x)) = _
  rw [inner_self_eq_norm_sq,H.change i j x ⟨hx,hj⟩,D.equation i j x ⟨hx,hj⟩,
    norm_mul,mul_pow,mul_assoc]

end Reference
end DivisorNeighborhoods
