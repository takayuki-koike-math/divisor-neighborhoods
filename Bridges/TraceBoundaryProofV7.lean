module

public import Bridges.TraceTestEquationV7
public import Bridges.TraceTestProofV7

/-!
# Theorem 1.1 from the boundary data in Lemma 2.3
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
    {mX : Kahler.Model CX (id : X → X) μ kX (LinearEquiv.refl ℂ (H n))}

/-- Use the same Kähler metric in the ambient weak equation and in the
neighborhood of the divisor. The weak equation and boundary regularity
then supply the scalar trace on each open sublevel. -/
theorem theorem_1_1_of_boundary_data (hn : 2 ≤ n)
    (hpc : MetricFrame.EnergyPoincare mX) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : LocalOperatorCharts μ Ω h mX)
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
    ∃ F : MetricFrame mX (MetricFrame.Tangent n),
    ∃ hF : ∀ x, Function.Bijective (F.frame x),
    ∃ s : SteinCover n Ω,
    ∃ P : ∀ j, SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)),
    let w := s.weights
    let Q := F.operators s
    let O := fun j => (Ω : Set X) ∩ (s.V j : Set X)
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
    let err := F.errors s hF (fun j => (F.error_bounds s hF hkΩ j).1)
      (fun j => (F.error_bounds s hF hkΩ j).2)
    (∀ u, WeakPoisson (dirichletGraph μ F.grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      ∀ j, Nonempty (Tensor.BoundaryProblems μ κ w j (O j) F.grad (err.form F.grad j)
        (P j) ((Q j).rhs ((2 : ℝ) • T ((2 * Real.pi) • a)) u))) →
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
          ∀ᶠ y in 𝓝 x, sectionLog cover e g' y = ↑(F (chartAt (H n) x y)).re) := by
  let := h.charted
  let := h.complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro L e κ N hd hv hω
  have : ν.IsOpenPosMeasure := PL.Patch.positive_volume κ.toBackground C N κ.isKahler
    (by simpa only [Fintype.card_fin] using hd) hv
  obtain ⟨R,hR⟩ := Tensor.reader_exists κ ν
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨F,hF,s,P,htop⟩ := theorem_1_1_of_local_pseudoconvexity (T := Tensor.trace μ n)
    μ Ω h C hn hpc hc hkΩ he hr hk hy cover (Tensor.forms n Ω) (R.field μ)
    (R.injective μ hn) (Tensor.trace_cont μ) hp
  refine ⟨R,hR,F,hF,s,P,?_⟩
  intro w Q O T
  let j₀ := s.first
  obtain ⟨m,hforms,g,K,a,R₀,hK,hY,hout,⟨_,ha⟩,hcurv,hclosed,hs,hdist⟩ :=
    htop (Tensor.weight μ w j₀) (Tensor.partition μ w j₀)
      (Tensor.weight_symm μ w j₀) (Tensor.trace_weight μ w j₀) e κ N hd hv
      (R.pairing μ w j₀ hn) (fun g K hk h0 =>
        ⟨Tensor.curvature_mem cover g,R.lift μ hn _ hk h0⟩)
  refine ⟨m,hforms,g,K,a,R₀,hK,hY,hout,ha,hcurv,hclosed,hs,?_⟩
  intro hdiv
  obtain ⟨TD,hact,heq,hfinal⟩ := hdist hdiv
  refine ⟨TD,hact,heq,?_⟩
  intro err hdata
  apply hfinal
  intro u f hu hf
  refine ⟨Tensor.levi_mem hf.1,?_⟩
  intro j v hv
  obtain ⟨q⟩ := hdata u hu j
  have hpc' := MetricFrame.poincare mX F hpc
  obtain ⟨C₀,hC₀⟩ := local_poincare (μ := μ) (U := O j) inter_subset_left hc hkΩ he
    F.grad hpc' (localTest F.grad (O j)) (fun _ => rfl)
  obtain ⟨J,hJ⟩ := local_inclusion (localTest F.grad (O j)) (localTest_dense _ _) hC₀
  obtain ⟨q'⟩ := q.finite m F (by omega) hω inter_subset_left hJ
  have hχ := (hω.restrict_test (by omega) (s.smooth j)).1
  exact q'.steinData m R hn s j (Q j) hχ hu.1 hf.1 hf.2 hv J hJ

end DivisorNeighborhoods.Trace
