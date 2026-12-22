module

public import Bridges.Dirichlet.RawLocal
public import Bridges.Dirichlet.IntegralSum
public import Bridges.Dirichlet.LocalTest
public import Bridges.Dirichlet.SmoothGradient

/-! # From the Stein sublevels to the two integrals in Lemma 2.3 -/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace

open Set Filter Kahler MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [ConnectedSpace X]
    {rX : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model rX) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model rX) ∞ X]
    {IX : Type} {cX : IX → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model rX)}
    {kX : Kahler.Background (H n) X}
    (N : Kahler.Domain (H n) cX (id : X → X))
    (CX : ANNS.OrientedAtlasIntegral.OrientedCover cX)
    (hkX : kX.IsKahler) (hd : 2 * Fintype.card (Fin n) = rX+1)
    (hv : N.HasVolume CX kX μ)

local notation "mX" => (N.model (b := LinearEquiv.refl ℂ (H n)) CX continuous_id hkX hd hv)
local notation "hΩ" => (OnOpen.pure n Ω)

open ANNS.ScalarExteriorProduct Exterior Lecture Coefficients Forms

open Classical in
/-- Coefficient of df ∧ dᶜf ∧ ddᶜφ ∧ Bω relative to Kähler volume.
Only the values inside Ω enter the integral. -/
def dirichletError (f : Ω → ℝ) (φ : X → ℝ) (x : X) : ℝ :=
  letI := (hΩ).charted
  if hx : x ∈ Ω then
    let df := diff (H n) f ⟨x,hx⟩
    ((mX).top x (put (first df) * (put (conjugateDiff df) *
      (put (levi (H n) φ x) * ((mX).ev x (mX).Ω) ^ (n-2))))).re / (n-2).factorial
  else 0

theorem local_estimate (hp : LocallyPseudoconvex n Ω) (hn : 2 ≤ n) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (F : MetricFrame mX (MetricFrame.Tangent n)) (hF : ∀ x, Function.Bijective (F.frame x))
    {u : Lp ℝ 2 μ × Lp (MetricFrame.Tangent n) 2 μ} {d : Lp ℝ 2 μ}
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω hΩ u.1 f) :
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    ∀ {κ : Kahler.Form (H n) Ω}, Tensor.Restriction kX κ → ∀ R : Tensor.Reader κ,
      let a := Tensor.hess f hf.1
      ∀ (V : TopologicalSpace.Opens X) (φ : X → ℝ),
      ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      tsupport φ ⊆ (V : Set X) →
      let U := (Ω : Set X) ∩ (V : Set X)
      let e := dirichletError N CX hkX hd hv f φ
      IntegrableOn e U μ ∧ Tensor.Estimate μ (R.extend a) φ (∫ x in U, e x ∂μ) := by
  let := (hΩ).charted
  let := (hΩ).complex ∞
  intro κ hω R a V φ hφ hk hpos hs U e
  obtain ⟨s⟩ := stein_cover hp hkΩ hc.nonempty
  obtain ⟨t,J,c,hc',hj⟩ := s.prescribe hφ hk hpos
  let err := F.errors t hF (fun i => (F.error_bounds t hF hkΩ i).1)
    (fun i => (F.error_bounds t hF hkΩ i).2)
  obtain ⟨hi,ht⟩ := err.partial hc' hφ hj u.2
  have htest : err.test φ u.2 =ᵐ[μ] e := by
    filter_upwards [Tensor.densityOp_of_smooth F hF hu.1 hf.1 hf.2] with x hx
    by_cases ho : x ∈ Ω
    · have heq := hx ho (levi (H n) φ x)
      have hd' := Tensor.diff_extendScalar (n := n) Ω f ⟨x,ho⟩
      dsimp only at hd'
      rw [hd'] at heq
      simp only [e,dirichletError,ErrorPairing.test,dite_eq_left ho]
      exact heq
    · simp [e,dirichletError,ErrorPairing.test,ho]
  refine ⟨(hi.congr htest).integrableOn,?_⟩
  have hi' : ∫ x in U, e x ∂μ = ∫ x, err.test φ u.2 x ∂μ :=
    (integral_congr_ae (ae_restrict_of_ae htest.symm)).trans (err.test_integral hs u.2)
  rw [hi']
  apply Tensor.estimate_sum J hc' (ψ := t.weights.φ) _ ht
  · intro j
    let P := (SteinPotential.of_stein (t.localStein j)).some
    obtain ⟨A,hA,hb⟩ := raw_patch N CX hkX hd hv hn hc hkΩ he F hF t j P hu hf hω R
    exact Tensor.estimate_of_patch (t.weights.nonneg j) A hA hb
  · intro x hx
    have ho : x ∈ Ω := by by_contra ho; exact hx (by simp [Tensor.Reader.extend,ho])
    exact (hj x ho).self_of_nhds

/-- Lemma 2.2 uses the full partition. Its error cancels before
any global integrability of the Hessian has been used. -/
theorem global_estimate (hp : LocallyPseudoconvex n Ω) (hn : 2 ≤ n) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (F : MetricFrame mX (MetricFrame.Tangent n)) (hF : ∀ x, Function.Bijective (F.frame x))
    {u : Lp ℝ 2 μ × Lp (MetricFrame.Tangent n) 2 μ} {d : Lp ℝ 2 μ}
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω hΩ u.1 f) :
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    ∀ {κ : Kahler.Form (H n) Ω}, Tensor.Restriction kX κ → ∀ R : Tensor.Reader κ,
      let a := Tensor.hess f hf.1
      Tensor.Estimate μ (R.extend a) (fun _ => 1) 0 := by
  let := (hΩ).charted
  let := (hΩ).complex ∞
  intro κ hω R a
  obtain ⟨s⟩ := stein_cover hp hkΩ hc.nonempty
  let err := F.errors s hF (fun i => (F.error_bounds s hF hkΩ i).1)
    (fun i => (F.error_bounds s hF hkΩ i).2)
  refine Tensor.estimate_sum Finset.univ zero_lt_one (ψ := s.weights.φ)
    (b := err.term u.2) ?_ (by rw [mul_zero]; exact err.cancellation u.2) ?_
  · intro x hx
    have ho : x ∈ Ω := by by_contra ho; exact hx (by simp [Tensor.Reader.extend,ho])
    rw [one_mul]
    exact (s.weights.one x (subset_closure ho)).self_of_nhds
  · intro j
    let P := (SteinPotential.of_stein (s.localStein j)).some
    obtain ⟨A,hA,hb⟩ := raw_patch N CX hkX hd hv hn hc hkΩ he F hF s j P hu hf hω R
    exact Tensor.estimate_of_patch (s.weights.nonneg j) A hA hb

end DivisorNeighborhoods.Trace
