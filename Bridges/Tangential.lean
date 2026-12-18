module

public import Bridges.Levi
public import Bridges.WedgeMass

/-!
# A consequence inside the transition region of the v7 truncation

This is a supplementary argument for Corollary 4.3. Move the truncation
so its first and second derivatives are both positive at a given high
level. The rank bound for this truncation controls the complex tangent
directions, without presupposing an integral on the level hypersurface.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Φ : M → ℝ} {U : Set M} {x : M}
open Coefficients

open Complex Connection

/-- A real tangent vector is complex tangential if its complex line
annihilates the real differential. -/
def ComplexTangent (g : E →L[ℝ] ℝ) (v : E) : Prop := g v = 0 ∧ g (I • v) = 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
theorem ComplexTangent.annihilate {g : E →L[ℝ] ℝ} {v : E} (hv : ComplexTangent g v)
    (c : ℂ) : g (c • v) = 0 := by
  have he : c • v = c.re • v + c.im • (I • v) := by
    have hr (r : ℝ) (w : E) : (r : ℂ) • w = r • w := IsScalarTower.algebraMap_smul ℂ r w
    rw [← hr,← hr,← mul_smul,← add_smul,Complex.re_add_im]
  rw [he,map_add,map_smul,map_smul,hv.1,hv.2,smul_zero,smul_zero,add_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
theorem Real11.null_vector {a : Piece E 2} (ha : Real11 a) {v : E}
    (he : ha.hermitian v = 0) (w : E) : a ![v,w] = 0 := by
  have h : (Real11.polar a v w).im = 0 :=
    congrArg (fun t : E →ₗ⋆[ℂ] ℂ => (t w).im) he
  simp only [Real11.polar,sub_im,I_mul_im,ha.real,zero_sub,neg_eq_zero] at h
  exact Complex.ext h (ha.real v w)

omit [FiniteDimensional ℝ E] in
theorem Real11.tangent_null {a : Piece E 2} (ha : Real11 a) (hr : ha.dim ≤ 1)
    {g : E →L[ℝ] ℝ} (hg : g ≠ 0) (hn : ∀ w, g w ≠ 0 → 0 < thetaEntry a w)
    {v : E} (hv : ComplexTangent g v) (w : E) : a ![v,w] = 0 := by
  apply ha.null_vector
  by_contra he
  let T := ha.hermitian
  let b : T.range := ⟨T v,v,rfl⟩
  have hb : b ≠ 0 := fun h => he (congrArg Subtype.val h)
  have : Nontrivial T.range := ⟨b,0,hb⟩
  have hdim : Module.finrank ℂ T.range = 1 :=
    le_antisymm hr Module.finrank_pos
  obtain ⟨u,hu⟩ : ∃ u : E, g u ≠ 0 := by
    by_contra! hz
    exact hg (ContinuousLinearMap.ext hz)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' b hb).mp hdim ⟨T u,u,rfl⟩
  have he' : T (u - c • v) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    exact (congrArg Subtype.val hc).symm
  have hn' := hn (u - c • v) (by rw [map_sub,hv.annihilate,sub_zero]; exact hu)
  rw [thetaEntry,ha.null_vector he',zero_re] at hn'
  exact lt_irrefl _ hn'

theorem active_truncation (t : ℝ) :
    ∃ c : ℝ, t - 1 < c ∧ 0 < deriv (Cutoff.truncate c) t ∧
      0 < deriv (deriv (Cutoff.truncate c)) t := by
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope Real.smoothTransition (show (0 : ℝ) < 1 by norm_num)
    Real.smoothTransition.continuous.continuousOn
    ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp)).differentiableOn
  refine ⟨t-s,by linarith [hs.2],?_⟩
  rw [Cutoff.deriv_truncate,deriv_comp_sub_const,sub_sub_cancel]
  refine ⟨Real.smoothTransition.pos_of_pos (by linarith [hs.1]),?_⟩
  rw [he,Real.smoothTransition.zero_of_nonpos le_rfl,Real.smoothTransition.one_of_one_le le_rfl]
  norm_num

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
theorem tangent_chain {f : E → ℝ} {z : E} {φ : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f z)
    (hφ : ContDiff ℝ ∞ φ) {v : E} (hv : ComplexTangent (fderiv ℝ f z) v) (w : E) :
    ddc (φ ∘ f) z ![v,w] = ((deriv φ (f z) : ℝ) : ℂ) * ddc f z ![v,w] := by
  have hc : ContDiffAt ℝ 2 (φ ∘ f) z := (hφ.of_le (by simp)).contDiffAt.comp z hf
  rw [ddc_eval hc,ddc_eval hf,chain₂ hφ hf,chain₂ hφ hf,hv.1,hv.2,← ofReal_mul]
  congr 1
  ring

/-- Vanishing on the complex tangent hyperplane, including the mixed
evaluations with an arbitrary second vector. -/
def TangentialZero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [ChartedSpace E M] (Φ : M → ℝ) (x : M) : Prop :=
  ∀ v, ComplexTangent (diff E Φ x) v → ∀ w, levi E Φ x ![v,w] = 0

def RegularFlat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [ChartedSpace E M] (Φ : M → ℝ) (x : M) : Prop :=
  diff E Φ x ≠ 0 → TangentialZero E Φ x

omit [FiniteDimensional ℝ E] in
theorem SmoothAt.tangent (hf : SmoothAt E Φ x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi E Φ x) v)
    {c : ℝ} (h₁ : 0 < deriv (Cutoff.truncate c) (Φ x))
    (h₂ : 0 < deriv (deriv (Cutoff.truncate c)) (Φ x))
    (hr : (hf.comp (Cutoff.smooth_truncate c)).leviRank ≤ 1) :
    RegularFlat E Φ x := by
  intro hg v hv w
  let φ := Cutoff.truncate c
  let a := levi E (φ ∘ Φ) x
  have hn (u : E) (hu : diff E Φ x u ≠ 0) : 0 < thetaEntry a u := by
    have he : thetaEntry a u = deriv φ (Φ x) * thetaEntry (levi E Φ x) u +
        deriv (deriv φ) (Φ x) * gradEntry (diff E Φ x) u := by
      have h := levi_chain (Cutoff.smooth_truncate c) hf.two u
      rw [localFn_center] at h
      exact h
    rw [he]
    have hpos : 0 < gradEntry (diff E Φ x) u :=
      div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)) (by positivity)
    exact add_pos_of_nonneg_of_pos (mul_nonneg h₁.le (hp u)) (mul_pos h₂ hpos)
  have hz := (hf.truncate_real c).tangent_null hr hg hn hv w
  have he := tangent_chain hf.two (Cutoff.smooth_truncate c) hv w
  rw [localFn_center] at he
  exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left (ofReal_ne_zero.mpr h₁.ne')

omit [FiniteDimensional ℝ E] in
theorem SmoothAt.high (hf : SmoothAt E Φ x)
    (hp : ∀ v, 0 ≤ thetaEntry (levi E Φ x) v)
    {t : ℝ} (hr : ∀ c : ℝ, t ≤ c → (hf.comp (Cutoff.smooth_truncate c)).leviRank ≤ 1)
    (hx : t + 1 < Φ x) : hf.leviRank ≤ 1 ∧ RegularFlat E Φ x := by
  constructor
  · have he : (hf.comp (Cutoff.smooth_truncate t)).leviRank = hf.leviRank := by
      let b := (Module.finBasis ℂ E).equivFun
      unfold SmoothAt.leviRank
      rw [← (hf.comp (Cutoff.smooth_truncate t)).real.matrix_rank b,← hf.real.matrix_rank b]
      exact rank_congr b (hf.truncate_eq hx) _ _
    exact he ▸ hr t le_rfl
  · obtain ⟨c,hc,h₁,h₂⟩ := active_truncation (Φ x)
    exact hf.tangent hp h₁ h₂ (hr c (by linarith))

end DivisorNeighborhoods.Kahler
