module

public import Bridges.TraceAmbientProofV7
public import Bridges.TraceOpenOperatorV7

/-!
# Theorem 1.1 on the open set with the restricted Kähler form and volume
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

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (Ω : TopologicalSpace.Opens X)

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X]

variable {I : Type} {U : I → Set Ω} {Y : Set Ω}

local notation "hΩ" => (OnOpen.pure n Ω)

variable {rX : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model rX) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model rX) ∞ X]
    {IX : Type} {cX : IX → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model rX)}
    {CX : ANNS.OrientedAtlasIntegral.OrientedCover cX}
    {kX : Kahler.Background (H n) X}
    (NX : Kahler.Domain (H n) cX (id : X → X))
    (hkX : kX.IsKahler) (hdX : 2 * Fintype.card (Fin n) = rX+1)
    (hvX : NX.HasVolume CX kX μ)

local notation "modelX" => (NX.model (b := LinearEquiv.refl ℂ (H n))
  CX continuous_id hkX hdX hvX)

/-- The single Kähler form of v7 supplies both models. The complex atlas,
oriented integration charts, domain form and volume formula on Ω are
constructed by restriction. The real divergence formula is used with
this same density. -/
theorem theorem_1_1_of_restriction (hn : 2 ≤ n)
    (hpc : MetricFrame.EnergyPoincare modelX) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : OnOpen.CoordinateDivergence modelX Ω)
    (hk : IsCompact Y) (hy : IsConnected Y) (cover : ∀ x : Ω, ∃ i, x ∈ U i)
    (hp : LocallyPseudoconvex n Ω) :
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    letI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
    letI : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
    let ν := μ.comap (Subtype.val : Ω → X)
    letI : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
    let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
    let C := OnOpen.oriented hne CX
    ∃ κ : Kahler.Form (H n) Ω, Tensor.Restriction kX κ ∧
    (OnOpen.restrict_domain hne NX).HasVolume C κ.toBackground ν ∧
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U} (e : Equations Y L),
    ∃ R : Tensor.Reader κ, R.regular ν ∧
    ∃ F : MetricFrame modelX (MetricFrame.Tangent n),
    ∃ _hF : ∀ x, Function.Bijective (F.frame x),
    ∃ s : SteinCover n Ω,
    ∃ P : ∀ j, SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)),
    let Q := F.operators s
    let T := Tensor.trace μ n
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H n)),
    (∀ v : (((OnOpen.restrict_domain hne NX).frames C).pair C).forms,
      ∃ w : m.B, (∀ x, m.ev x w = v.val x) ∧
        ∀ x, m.ev x (m.D.d w) = ((((OnOpen.restrict_domain hne NX).frames C).pair C).calculus.d v).val x) ∧
    ∃ (g : Reference L) (K : Set Ω) (a : Tensor.Space μ n) (R₀ : m.B),
    IsCompact K ∧ Y ⊆ interior K ∧ (∀ x ∉ K, g.radius cover e x ^ 2 = 1 ∧ g.curvature cover x = 0) ∧
    a.val = R.field μ ⟨g.curvature cover,Tensor.curvature_mem cover g⟩ ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω hΩ (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    ∀ _hdiv : ∀ i, (PL.frame hΩ e i).Sources,
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame hΩ e i))) ∧
    (∃ t : m.B →+ ℝ, (∀ z, t z = ∫ x, metricLog cover e g x * m.coeff z x ∂ν) ∧
      ∀ v, IsCompact (m.rep.support v) →
        TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) ∧
    ((∀ u, WeakPoisson (dirichletGraph μ F.grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      ∀ j, Tensor.BoundaryRegularity μ F.grad (P j)
        ((Q j).rhs ((2 : ℝ) • T ((2 * Real.pi) • a)) u)) →
    let q := TD (R₀ * m.Ω ^ (n-2)) / (n-2).factorial
    q ≤ 0 ∧ (q = 0 ↔ Nonempty (UnitaryFrames L)) ∧
      (q = 0 → (𝓝ˢ Y).HasBasis (fun O : Set Ω => IsOpen O ∧ IsConnected O ∧ Y ⊆ O ∧
        IsCompact (closure O) ∧ IsCompact (frontier O) ∧
        SmoothHypersurface (OnOpen.complexAtlas n Ω) (frontier O) ∧
        LeviLeaf.Flat (OnOpen.complexAtlas n Ω) (frontier O)) id) ∧
      (q = 0 → ∃ g' : Reference L, ∀ x, g'.curvature cover x = 0) ∧
      (∀ g' : Reference L, (∀ x, g'.curvature cover x = 0) →
        ExtendedPSH hΩ (sectionLog cover e g') ∧
        LocallyIntegrable (metricLog cover e g') ν ∧
        (∀ᵐ x ∂ν, sectionLog cover e g' x = ↑(metricLog cover e g' x)) ∧
        (∀ z, IsCompact (m.rep.support z) →
          (∫ x, metricLog cover e g' x * m.coeff (m.D.ddc z) x ∂ν) = TD z) ∧
        (∀ x, sectionLog cover e g' x = ⊥ ↔ x ∈ Y) ∧
        ∀ x ∉ Y, ∃ F : H n → ℂ, AnalyticAt ℂ F (chartAt (H n) x x) ∧
          ∀ᶠ y in 𝓝 x, sectionLog cover e g' y = ↑(F (chartAt (H n) x y)).re)) := by
  let := (hΩ).charted
  let := (hΩ).complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro hne C
  obtain ⟨κ,hω,hv⟩ := OnOpen.restriction hne NX CX hkX hvX
  refine ⟨κ,hω,hv,?_⟩
  intro L e
  exact theorem_1_1_of_ambient_volume μ Ω hΩ C NX hkX hdX hvX hn hpc hc hkΩ he
    (OnOpen.operator_charts modelX NX hkX hdX hvX hr) hk hy cover hp e κ (OnOpen.restrict_domain hne NX) hdX hv hω

end DivisorNeighborhoods.Trace
