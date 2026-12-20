module

public import Bridges.TraceStokesProofV7
public import Bridges.TraceLevelFormsV7

/-!
# Theorem 1.1 with the regular level charts constructed from the ambient Kähler form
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
    (Ω : TopologicalSpace.Opens X) {A : Atlas Ω} (h : A.Pure n)

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X]

variable {I : Type} {U : I → Set Ω} {Y : Set Ω}

variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Ω]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Ω]
    {I₀ : Type} {c : I₀ → OpenPartialHomeomorph Ω (ANNS.BoxFormStokes.Model r)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)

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

/-- The two Stokes rules, their boundary evaluations and the level atlases
now follow from the ambient Kähler form with its volume in real coordinates.
The scalar Dirichlet boundary regularity remains an explicit input. -/
theorem theorem_1_1_of_ambient_volume (hn : 2 ≤ n)
    (hpc : MetricFrame.EnergyPoincare modelX) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : LocalOperatorCharts μ Ω h modelX)
    (hk : IsCompact Y) (hy : IsConnected Y) (cover : ∀ x : Ω, ∃ i, x ∈ U i)
    (hp : LocallyPseudoconvex n Ω) :
    letI := h.charted
    letI := h.complex ∞
    letI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
    letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
    letI : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
    let ν := μ.comap (Subtype.val : Ω → X)
    letI : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
      (e : Equations Y L) (κ : Kahler.Form (H n) Ω)
      (N : Kahler.Domain (H n) c (id : Ω → Ω))
      (_hd : 2 * Fintype.card (Fin n) = r+1) (_hv : N.HasVolume C κ.toBackground ν)
      (_hω : Tensor.Restriction kX κ),
    ∃ R : Tensor.Reader κ, R.regular ν ∧
    ∃ F : MetricFrame modelX (MetricFrame.Tangent n),
    ∃ _hF : ∀ x, Function.Bijective (F.frame x),
    ∃ s : SteinCover n Ω,
    ∃ P : ∀ j, SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)),
    let Q := F.operators s
    let T := Tensor.trace μ n
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H n)),
    (∀ v : ((N.frames C).pair C).forms,
      ∃ w : m.B, (∀ x, m.ev x w = v.val x) ∧
        ∀ x, m.ev x (m.D.d w) = (((N.frames C).pair C).calculus.d v).val x) ∧
    ∃ (g : Reference L) (K : Set Ω) (a : Tensor.Space μ n) (R₀ : m.B),
    IsCompact K ∧ Y ⊆ interior K ∧ (∀ x ∉ K, g.radius cover e x ^ 2 = 1 ∧ g.curvature cover x = 0) ∧
    a.val = R.field μ ⟨g.curvature cover,Tensor.curvature_mem cover g⟩ ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω h (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    ∀ _hdiv : ∀ i, (PL.frame h e i).Sources,
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame h e i))) ∧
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
        SmoothHypersurface A (frontier O) ∧ LeviLeaf.Flat A (frontier O)) id) ∧
      (q = 0 → ∃ g' : Reference L, ∀ x, g'.curvature cover x = 0) ∧
      (∀ g' : Reference L, (∀ x, g'.curvature cover x = 0) →
        ExtendedPSH h (sectionLog cover e g') ∧
        LocallyIntegrable (metricLog cover e g') ν ∧
        (∀ᵐ x ∂ν, sectionLog cover e g' x = ↑(metricLog cover e g' x)) ∧
        (∀ z, IsCompact (m.rep.support z) →
          (∫ x, metricLog cover e g' x * m.coeff (m.D.ddc z) x ∂ν) = TD z) ∧
        (∀ x, sectionLog cover e g' x = ⊥ ↔ x ∈ Y) ∧
        ∀ x ∉ Y, ∃ F : H n → ℂ, AnalyticAt ℂ F (chartAt (H n) x x) ∧
          ∀ᶠ y in 𝓝 x, sectionLog cover e g' y = ↑(F (chartAt (H n) x y)).re)) := by
  let := h.charted
  let := h.complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro L e κ N hd hv hω
  obtain ⟨R,hR,F,hF,s,P,htop⟩ := theorem_1_1_of_level_charts μ Ω h C hn hpc hc hkΩ he
    hr hk hy cover hp e κ N hd hv hω
  refine ⟨R,hR,F,hF,s,P,?_⟩
  intro Q T
  obtain ⟨m,hforms,g,K,a,R₀,hK,hY,hout,ha,hcurv,hclosed,hs,hdist⟩ := htop
  refine ⟨m,hforms,g,K,a,R₀,hK,hY,hout,ha,hcurv,hclosed,hs,?_⟩
  intro hdiv
  obtain ⟨TD,hact,heq,hfinal⟩ := hdist hdiv
  exact ⟨TD,hact,heq,hfinal fun j l => Tensor.level_charts NX CX hkX hdX hvX (P j) l⟩

end DivisorNeighborhoods.Trace
