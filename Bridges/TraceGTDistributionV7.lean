module

public import Bridges.TraceGTSobolevV7

/-!
# Compactly supported weak derivatives and tempered distributions

Use the measure-preserving coordinate map of ANNS I.8. Complexify the
real functions in the chart, then test the real and imaginary parts of
a Schwartz function after inserting a cutoff equal to one near the
supports of both functions in each weak derivative identity.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence ANNS.EllipticLocal LineDeriv
open scoped Topology ContDiff SchwartzMap TemperedDistribution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {r : ℕ} {j : Fin (r+1)} {f d : Box r → ℝ}
local notation "E" => Euclidean (r+1)
local notation "T" => ANNS.EllipticLocal.flatten (r+1)
local notation "D" => directions (r+1)

private theorem all_tests (hf : HasCompactSupport f) (hd : HasCompactSupport d)
    (he : ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, f z * partialR j φ z) = -(∫ z, d z * φ z))
    (φ : Box r → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ z, f z * partialR j φ z) = -(∫ z, d z * φ z) := by
  let K := tsupport f ∪ tsupport d
  obtain ⟨a,ha,_,h₁⟩ := ANNS.CompactSchwartzCutoffs.exists_cutoff
    (hf.isCompact.union hd.isCompact) isOpen_univ (subset_univ _)
  let w : Box r → ℝ := Complex.reCLM ∘ a
  have hw : HasCompactSupport w := ha.comp_left (map_zero Complex.reCLM)
  have hws : ContDiff ℝ ∞ w := Complex.reCLM.contDiff.comp (a.smooth ⊤)
  have hloc (x) (hx : x ∈ K) : w * φ =ᶠ[𝓝 x] φ := by
    filter_upwards [h₁.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [w,hy]
  have hl : (fun z => f z * partialR j φ z) = fun z => f z * partialR j (w * φ) z := by
    funext z
    by_cases h : z ∈ tsupport f
    · rw [partialR,partialR,(hloc z (Or.inl h)).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hr : (fun z => d z * φ z) = fun z => d z * (w * φ) z := by
    funext z
    by_cases h : z ∈ tsupport d
    · rw [(hloc z (Or.inr h)).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport h]
  rw [hl,hr]
  exact he (w * φ) (hws.mul hφ) hw.mul_right

private theorem lift_mem (hf : MemLp f 2 volume) :
    MemLp (fun y : E => (f (T y) : ℂ)) 2 volume :=
  (hf.ofReal (K := ℂ)).comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin (r+1)))

private def liftReal (hf : MemLp f 2 volume) : Lp ℂ 2 (volume : Measure E) :=
  (lift_mem hf).toLp _

private def realTest (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(E,ℂ)) (z : Box r) := L (ψ ((T).symm z))

private theorem test_smooth (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(E,ℂ)) :
    ContDiff ℝ ∞ (realTest L ψ) :=
  L.contDiff.comp ((ψ.smooth ⊤).comp ((T).symm.contDiff))

private theorem test_partial (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(E,ℂ)) :
    partialR j (realTest L ψ) = realTest L (∂_{D j} ψ) := by
  funext z
  have h := L.hasFDerivAt.comp z (((ψ.differentiable _).hasFDerivAt).comp z
    (T).symm.hasFDerivAt)
  change fderiv ℝ (L ∘ (ψ ∘ (T).symm)) z (Pi.basisFun ℝ (Fin (r+1)) j) = L ((∂_{D j} ψ) ((T).symm z))
  rw [h.fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rfl

private theorem pairing_lift (hf : MemLp f 2 volume) (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(E,ℂ)) :
    L ((Lp.toTemperedDistribution (liftReal hf)) ψ) = ∫ z, f z * realTest L ψ z := by
  have hi : Integrable (fun y : E => ψ y • liftReal hf y) volume :=
    (ψ.memLp 2 volume).integrable_mul (Lp.memLp (liftReal hf))
  have hT : MeasurePreserving T volume volume := PiLp.volume_preserving_ofLp (Fin (r+1))
  rw [Lp.toTemperedDistribution_apply,← L.integral_comp_comm hi,
    ← hT.integral_comp (T).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  have he : liftReal hf =ᵐ[volume] fun y : E => (f (T y) : ℂ) := (lift_mem hf).coeFn_toLp
  filter_upwards [he] with y hy
  rw [hy,realTest,ContinuousLinearEquiv.symm_apply_apply,smul_eq_mul,mul_comm,
    ← Complex.real_smul,map_smul,smul_eq_mul]

private theorem derivative_lift (hf : MemLp f 2 volume) (hd : MemLp d 2 volume)
    (hf' : HasCompactSupport f) (hd' : HasCompactSupport d)
    (he : ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, f z * partialR j φ z) = -(∫ z, d z * φ z)) :
    ∂_{D j} (Lp.toTemperedDistribution (liftReal hf)) =
      Lp.toTemperedDistribution (liftReal hd) := by
  ext ψ
  rw [TemperedDistribution.lineDerivOp_apply_apply,map_neg]
  have h (L : ℂ →L[ℝ] ℝ) :
      L (-((Lp.toTemperedDistribution (liftReal hf)) (∂_{D j} ψ))) =
      L ((Lp.toTemperedDistribution (liftReal hd)) ψ) := by
    rw [map_neg,pairing_lift hf,pairing_lift hd,← test_partial,
      all_tests hf' hd' he _ (test_smooth L ψ),neg_neg]
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

/-- A class of compactly supported L² functions closed under weak
coordinate derivatives admits smooth representatives. -/
theorem smooth_of_closed_derivatives (H : (Box r → ℝ) → Prop)
    (hL : ∀ g, H g → MemLp g 2 volume)
    (hc : ∀ g, H g → HasCompactSupport g)
    (hd : ∀ g, H g → ∀ k, ∃ d, H d ∧ ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∫ z, g z * partialR k φ z) = -(∫ z, d z * φ z))
    {f : Box r → ℝ} (hf : H f) :
    ∃ F : Box r → ℝ, ContDiff ℝ ∞ F ∧ F =ᵐ[volume] f := by
  let P := fun v : Lp ℂ 2 (volume : Measure E) =>
    ∃ g : Box r → ℝ, ∃ hg : H g, v = liftReal (hL g hg)
  have hp : ∀ v, P v → ∀ k, ∃ w, P w ∧
      ∂_{D k} (Lp.toTemperedDistribution v) = Lp.toTemperedDistribution w := by
    rintro _ ⟨g,hg,rfl⟩ k
    obtain ⟨d,hd',he⟩ := hd g hg k
    exact ⟨liftReal (hL d hd'),⟨d,hd',rfl⟩,
      derivative_lift (hL g hg) (hL d hd') (hc g hg) (hc d hd') he⟩
  obtain ⟨F,hF,he⟩ := smooth_tempered P hp
    (show P (liftReal (hL f hf)) from ⟨f,hf,rfl⟩)
  refine ⟨Complex.reCLM ∘ (F ∘ (T).symm),
    Complex.reCLM.contDiff.comp (hF.comp (T).symm.contDiff),?_⟩
  have hT : MeasurePreserving (T).symm volume volume :=
    PiLp.volume_preserving_toLp (Fin (r+1))
  have he' : F =ᵐ[volume] fun y : E => (f (T y) : ℂ) :=
    he.trans (lift_mem (hL f hf)).coeFn_toLp
  filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp he'] with z hz
  change F ((T).symm z) = (f (T ((T).symm z)) : ℂ) at hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at hz
  exact congrArg Complex.reCLM hz

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
