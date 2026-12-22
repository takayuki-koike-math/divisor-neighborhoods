module

public import Bridges.Dirichlet.FromWeak
public import Bridges.Dirichlet.PoissonInput
public import Bridges.Dirichlet.Results

/-!
# The stand-alone statements of Lemmas 2.3 and 2.2

The function is given on Ω. Membership in the zero-boundary Sobolev
space means that it represents the scalar component of a pair in the
closed Dirichlet graph. The Kähler measure, metric frame and restricted
form are constructed from the ambient Kähler form.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000

open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    (Ω : TopologicalSpace.Opens X)

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [ConnectedSpace X]

local notation "hΩ" => (OnOpen.pure n Ω)

open Oka.Stein

/-- Lemma 2.3. The test lives on V and the two integrals are on Ω ∩ V.
The proof refines along the Stein cover from local pseudoconvexity, so
it needs no choice of a single chart on V. -/
theorem lemma_2_3_of_kahler_form {kX : Kahler.Background (H n) X}
    (hkX : kX.IsKahler) (hn : 2 ≤ n) (hp : LocallyPseudoconvex n Ω)
    (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    let hd : 2 * Fintype.card (Fin n) = 2*n-1+1 := by rw [Fintype.card_fin]; omega
    let G := (Ambient.realize hkX hd).some
    letI := G.charts
    letI := G.smooth
    let μ := G.μ
    letI := G.finite
    let mX := G.domain.model (b := LinearEquiv.refl ℂ (H n)) G.cover continuous_id hkX hd G.volume
    let F := (MetricFrame.exists_frame mX (by omega : 1 ≤ n)).choose
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    let κ := (OnOpen.restrict_form Ω hkX).choose
    ∀ (f : Ω → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f),
      (∃ u ∈ dirichletGraph μ F.grad (Ω : Set X), ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, u.1 x = f ⟨x,hx⟩) →
      MemLp (fun y => (4 * Real.pi) * curvatureTrace κ.toBackground (levi (H n) f) y)
        2 (μ.comap (Subtype.val : Ω → X)) →
      ∀ (V : TopologicalSpace.Opens X), IsCompact (closure (V : Set X)) →
      SteinManifold (H n) (Ω ⊓ V) n →
      ∀ φ : V → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        Tensor.LocalResult μ κ (Tensor.hess f hf) V (LocalTest.extend φ)
          (dirichletError G.domain G.cover hkX hd G.volume f (LocalTest.extend φ)) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro hd G
  let := G.charts
  let := G.smooth
  intro μ
  let := G.finite
  intro mX F
  let := (hΩ).charted
  let := (hΩ).complex ∞
  intro κ f hf hmem hΔ
  obtain ⟨u,hu,heq⟩ := hmem
  have hn' : 1 ≤ n := by omega
  have hF : ∀ x, Function.Bijective (F.frame x) := (MetricFrame.exists_frame mX hn').choose_spec
  have hr : Tensor.Restriction kX κ := (OnOpen.restrict_form Ω hkX).choose_spec.1
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : SigmaCompactSpace Ω := VersionSeven.domain_sigma (H n) Ω.isOpen
  let : IsFiniteMeasure (μ.comap (Subtype.val : Ω → X)) := finite_volume μ Ω hkΩ
  let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
  let m := (OnOpen.restrict_domain hne G.domain).model (b := LinearEquiv.refl ℂ (H n))
    (OnOpen.oriented hne G.cover) continuous_id κ.isKahler hd
    (OnOpen.restrict_volume hne G.domain G.cover G.volume (OnOpen.restrict_form Ω hkX).choose_spec.2)
  have hw := Tensor.weakPoisson_of_laplace m F hn' hr hu hf heq
    ((Tensor.memLp_interiorLaplace_iff (μ := μ) κ f).mpr hΔ)
  obtain ⟨R,_⟩ := Tensor.reader_exists κ (μ.comap (Subtype.val : Ω → X))
  intro V _ _ φ hφ hk hpos
  obtain ⟨hs,ht,hp',hsupp⟩ := LocalTest.extension hφ hk hpos
  obtain ⟨hi,hb⟩ := local_estimate G.domain G.cover hkX hd G.volume hp hn hc hkΩ he
    F hF hw (f := f) ⟨hf,heq⟩ hr R V (LocalTest.extend φ) hs ht hp' hsupp
  exact Tensor.local_result R hn _ hp' hs.continuous.measurable hsupp hi hb

/-- Lemma 2.2. The unweighted complex Hessian belongs to L² and the
integral of its exterior square against Bω is nonnegative. -/
theorem lemma_2_2_of_kahler_form {kX : Kahler.Background (H n) X}
    (hkX : kX.IsKahler) (hn : 2 ≤ n) (hp : LocallyPseudoconvex n Ω)
    (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    let hd : 2 * Fintype.card (Fin n) = 2*n-1+1 := by rw [Fintype.card_fin]; omega
    let G := (Ambient.realize hkX hd).some
    letI := G.charts
    letI := G.smooth
    let μ := G.μ
    letI := G.finite
    let mX := G.domain.model (b := LinearEquiv.refl ℂ (H n)) G.cover continuous_id hkX hd G.volume
    let F := (MetricFrame.exists_frame mX (by omega : 1 ≤ n)).choose
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    let κ := (OnOpen.restrict_form Ω hkX).choose
    ∀ (f : Ω → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f),
      (∃ u ∈ dirichletGraph μ F.grad (Ω : Set X), ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, u.1 x = f ⟨x,hx⟩) →
      MemLp (fun y => (4 * Real.pi) * curvatureTrace κ.toBackground (levi (H n) f) y)
        2 (μ.comap (Subtype.val : Ω → X)) →
      Tensor.GlobalResult μ κ (Tensor.hess f hf) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro hd G
  let := G.charts
  let := G.smooth
  intro μ
  let := G.finite
  intro mX F
  let := (hΩ).charted
  let := (hΩ).complex ∞
  intro κ f hf hmem hΔ
  obtain ⟨u,hu,heq⟩ := hmem
  have hn' : 1 ≤ n := by omega
  have hF : ∀ x, Function.Bijective (F.frame x) := (MetricFrame.exists_frame mX hn').choose_spec
  have hr : Tensor.Restriction kX κ := (OnOpen.restrict_form Ω hkX).choose_spec.1
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : SigmaCompactSpace Ω := VersionSeven.domain_sigma (H n) Ω.isOpen
  let : IsFiniteMeasure (μ.comap (Subtype.val : Ω → X)) := finite_volume μ Ω hkΩ
  let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
  let m := (OnOpen.restrict_domain hne G.domain).model (b := LinearEquiv.refl ℂ (H n))
    (OnOpen.oriented hne G.cover) continuous_id κ.isKahler hd
    (OnOpen.restrict_volume hne G.domain G.cover G.volume (OnOpen.restrict_form Ω hkX).choose_spec.2)
  have hw := Tensor.weakPoisson_of_laplace m F hn' hr hu hf heq
    ((Tensor.memLp_interiorLaplace_iff (μ := μ) κ f).mpr hΔ)
  obtain ⟨R,_⟩ := Tensor.reader_exists κ (μ.comap (Subtype.val : Ω → X))
  have hb := global_estimate G.domain G.cover hkX hd G.volume hp hn hc hkΩ he
    F hF hw (f := f) ⟨hf,heq⟩ hr R
  exact Tensor.global_result R hn _ hb

end DivisorNeighborhoods.Trace
