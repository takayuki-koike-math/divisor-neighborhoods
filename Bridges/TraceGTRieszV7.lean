module

public import Bridges.TraceGTWeakV7

/-!
# Weak Hessian on the open side of the boundary chart

The test-function estimate is in the norm of the whole ball. Factoring
through the image in that space gives L² representatives. The conclusion
tests them only on the smaller open half-ball.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} (H : HalfBallProblem i p R A g v u)

local notation "B" => Metric.ball p R
local notation "μB" => volume.restrict (Metric.ball p R)

/-- Real version of the range argument of
`ANNS.EllipticLocal.represent_dominated` in ANNS I.8. -/
private theorem represent_real {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : X →ₗ[ℝ] E) (T : X →ₗ[ℝ] ℝ) {c : ℝ} (hc : ∀ f, ‖T f‖ ≤ c * ‖L f‖) :
    ∃ w : E, ∀ f, T f = inner ℝ w (L f) := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective L.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  have he (z : LinearMap.range L) : L (s z) = z.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs z)
  let ψ := (T.comp s).mkContinuous c fun z => by
    simpa only [LinearMap.comp_apply,he,Submodule.norm_coe] using hc (s z)
  obtain ⟨φ,hφ,_⟩ := exists_extension_norm_eq (LinearMap.range L) ψ
  obtain ⟨w,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective φ
  refine ⟨w,fun f => ?_⟩
  have hp : T (f - s (L.rangeRestrict f)) = 0 := by
    apply norm_le_zero_iff.mp
    apply (hc _).trans
    rw [map_sub,he,show (L.rangeRestrict f).val = L f from rfl,sub_self,norm_zero,mul_zero]
  rw [map_sub,sub_eq_zero] at hp
  exact hp.trans (hφ (L.rangeRestrict f)).symm

private def tests (U : Set (Box r)) : Submodule ℝ (Box r → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ U ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const,by simp,HasCompactSupport.zero⟩
  add_mem' := fun {f g} hf hg =>
    ⟨hf.1.add hg.1,(tsupport_add f g).trans (union_subset hf.2.1 hg.2.1),
      hf.2.2.add hg.2.2⟩
  smul_mem' := fun c f hf =>
    ⟨hf.1.const_smul c,(tsupport_smul_subset_right (fun _ => c) f).trans hf.2.1,
      HasCompactSupport.smul_left (f := fun _ => c) hf.2.2⟩

private def testPartial (U : Set (Box r)) (k : Fin (r+1)) : tests U →ₗ[ℝ] tests U where
  toFun f := ⟨partialR k f.val,
    (f.property.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    (tsupport_fderiv_apply_subset ℝ _).trans f.property.2.1,
    f.property.2.2.fderiv_apply ℝ _⟩
  map_add' f g := by
    apply Subtype.ext
    change partialR k (f.val + g.val) = partialR k f.val + partialR k g.val
    funext z
    rw [partialR,fderiv_add (f.property.1.differentiable (by simp) z)
      (g.property.1.differentiable (by simp) z)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    change partialR k (c • f.val) = c • partialR k f.val
    funext z
    rw [partialR,fderiv_const_smul (f.property.1.differentiable (by simp) z)]
    rfl

private theorem testMem {U : Set (Box r)} (f : tests U) : MemLp f.val 2 μB :=
  (memLp_two_iff_integrable_sq f.property.1.continuous.aestronglyMeasurable).mpr
    (((f.property.1.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall p R)).mono_set Metric.ball_subset_closedBall)

private def testLp (U : Set (Box r)) : tests U →ₗ[ℝ] Lp ℝ 2 μB where
  toFun f := (testMem f).toLp _
  map_add' f g := (testMem f).toLp_add (testMem g)
  map_smul' c f := MemLp.toLp_const_smul c (testMem f)

private theorem test_pair {U : Set (Box r)} (f : tests U) {b : Lp ℝ 2 μB}
    (hb : b =ᵐ[μB] u) :
    inner ℝ b (testLp U f) = ∫ z in B, u z * f.val z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have he : (testLp U f : Lp ℝ 2 μB) =ᵐ[μB] f.val := (testMem f).coeFn_toLp
  filter_upwards [hb,he] with z hz hz'
  rw [hz,hz',Real.inner_apply,mul_comm]

include H in
/-- A bound for the distributional second derivatives gives one L² function
for every pair of indices, independent of the test function. -/
theorem hessian_representatives
    (hb : ∃ C : ℝ, ∀ j k, ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Metric.ball p (R/4) ∩ {z | 0 < z i} → HasCompactSupport φ →
      |∫ z in B, u z * partialR j (partialR k φ) z| ≤
        C * Real.sqrt (∫ z in B, (φ z)^2)) :
    ∀ j k, ∃ w : Lp ℝ 2 μB, ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      tsupport φ ⊆ Metric.ball p (R/4) ∩ {z | 0 < z i} → HasCompactSupport φ →
      (∫ z in B, u z * partialR j (partialR k φ) z) = ∫ z in B, w z * φ z := by
  obtain ⟨b,he,_⟩ := H.scalar_limit
  obtain ⟨C,hC⟩ := hb
  intro j k
  let U := Metric.ball p (R/4) ∩ {z | 0 < z i}
  let L : tests U →ₗ[ℝ] Lp ℝ 2 μB := testLp U
  let T := (innerₗ _ b).comp (L.comp ((testPartial U j).comp (testPartial U k)))
  have hp (f : tests U) : T f = ∫ z in B, u z * partialR j (partialR k f.val) z :=
    test_pair (testPartial U j (testPartial U k f)) he
  have hc (f : tests U) : ‖T f‖ ≤ C * ‖L f‖ := by
    have hn : ‖L f‖ ^ 2 = ∫ z in B, (f.val z)^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      have hL : L f =ᵐ[μB] f.val := (testMem f).coeFn_toLp
      filter_upwards [hL] with z hz
      rw [hz,Real.inner_apply,pow_two]
    have h := hC j k f.val f.property.1 f.property.2.1 f.property.2.2
    rw [← hn,Real.sqrt_sq (norm_nonneg _)] at h
    rwa [hp,Real.norm_eq_abs]
  obtain ⟨w,hw⟩ := represent_real L T hc
  refine ⟨w,fun φ hφ hs hcpt => ?_⟩
  let f : tests U := ⟨φ,hφ,hs,hcpt⟩
  exact (hp f).symm.trans ((hw f).trans
    (test_pair f (b := w) (u := fun z => w z) EventuallyEq.rfl))

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
