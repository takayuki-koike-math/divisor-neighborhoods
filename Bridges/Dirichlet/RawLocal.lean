module

public import Bridges.Dirichlet.LocalProblems
public import Bridges.Dirichlet.WeightedLimit

/-!
# The local estimate in Lemma 2.3

On each Stein patch the regular Dirichlet problems recover the Levi
form of the original function wherever the weight is positive.
-/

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

/-- Local square estimate with the error form of the partition of unity.
No integrability of the Levi form near the boundary is assumed. -/
theorem raw_patch (hn : 2 ≤ n) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (F : MetricFrame mX (MetricFrame.Tangent n)) (hF : ∀ x, Function.Bijective (F.frame x))
    (s : SteinCover n Ω) (j : s.ι) (P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)))
    {u : Lp ℝ 2 μ × Lp (MetricFrame.Tangent n) 2 μ} {d : Lp ℝ 2 μ}
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω hΩ u.1 f) :
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    ∀ {κ : Kahler.Form (H n) Ω}, Tensor.Restriction kX κ → ∀ R : Tensor.Reader κ,
      let a := Tensor.hess f hf.1
      let err := F.errors s hF (fun i => (F.error_bounds s hF hkΩ i).1)
        (fun i => (F.error_bounds s hF hkΩ i).2)
      ∃ A : Tensor.Space μ n,
        (⇑A =ᵐ[μ] fun x => Real.sqrt (s.weights.φ j x) • R.extend a x) ∧
          -(err.term u.2 j) ≤ square (Tensor.trace μ n) A := by
  let := (hΩ).charted
  let := (hΩ).complex ∞
  intro κ hω R a err
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : IsFiniteMeasure (μ.comap (Subtype.val : Ω → X)) := finite_volume μ Ω hkΩ
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
  have hcoeff (y : Ω) : κ.toBackground.coeff y y = kX.coeff y.val y.val := by
    rw [hω.metric y, (OnOpen.inclusion_germ Ω y).fderiv_eq, fderiv_id]
    rfl
  let m := (OnOpen.restrict_domain hne N).model (b := LinearEquiv.refl ℂ (H n))
    (OnOpen.oriented hne CX) continuous_id κ.isKahler hd
    (OnOpen.restrict_volume hne N CX hv hcoeff)
  let b := (2 : ℝ)⁻¹ • d
  have heq : (2 : ℝ) • b = d := smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0) d
  rw [← heq] at hu
  obtain ⟨q⟩ := local_boundary_problems N CX hkX hd hv hn hc hkΩ he F hF s j P hu hf hω
  have hpc := MetricFrame.poincare mX F (Poincare.energy_poincare N CX hkX hd hv (by omega))
  let O := (Ω : Set X) ∩ (s.V j : Set X)
  obtain ⟨C₀,hC₀⟩ := local_poincare (μ := μ) (U := O) inter_subset_left hc hkΩ he
    F.grad hpc (localTest F.grad O) (fun _ => rfl)
  obtain ⟨J,hJ⟩ := local_inclusion (localTest F.grad O) (localTest_dense _ _) hC₀
  obtain ⟨q'⟩ := q.finite m F (by omega) hω inter_subset_left hJ
  have hχ := (hω.restrict_test (by omega) (s.smooth j)).1
  have hlocal (v : localGradients F.grad O) (hv : v.val = ((F.operators s j).cut u).2) :=
    q'.steinData m R hn s j (F.operators s j) hχ hu.1 hf.1 hf.2 hv J hJ
  obtain ⟨ex,_⟩ := CutoffOperators.exhaustion (j := j) F err P hpc hc hkΩ he hu hlocal
  exact Tensor.weighted_limit μ R a s.weights s.first j (ex.dirichlet hn)

end DivisorNeighborhoods.Trace
