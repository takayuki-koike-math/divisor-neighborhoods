module

public import Bridges.TraceCutoffV7
public import Bridges.TracePoincareLelongV7
public import Bridges.TraceExhaustionV7

/-!
# Theorem 1.1 from the local hypotheses of Section 2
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
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (Ω : TopologicalSpace.Opens X) {A : Atlas Ω} (h : A.Pure n)
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [CompleteSpace B] (grad : smoothTests (H n) X →ₗ[ℝ] B)

variable {I : Type} {U : I → Set Ω} {Y : Set Ω}
    {E V D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] Lp ℝ 2 μ}

/-- Identify the local gradient space with its zero-extended subspace.
These are identifications of test gradients, independent of the solution. -/
structure LocalEnergy (O : Set X) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  test : testsIn (H n) O →ₗ[ℝ] V
  dense : DenseRange test
  embed : V →ₗᵢ[ℝ] B
  agrees : ∀ v, embed (test v) = grad v.val

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X] [CompleteSpace B] in
theorem LocalEnergy.member {O : Set X} (L : LocalEnergy grad O V) {u : Lp ℝ 2 μ × B}
    (hu : u ∈ dirichletGraph μ grad O) : ∃ v, L.embed v = u.2 := by
  have hi : IsClosed (Set.range L.embed) := L.embed.isometry.isClosedEmbedding.isClosed_range
  suffices hh : (dirichletGraph μ grad O : Set (Lp ℝ 2 μ × B)) ⊆
      Prod.snd ⁻¹' Set.range L.embed by exact hh hu
  apply closure_minimal _ (hi.preimage continuous_snd)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨L.test ⟨v,hv⟩,L.agrees _⟩

section Local
variable {μ Ω grad} {s : SteinCover n Ω} {j : s.ι}
    {w : E →ₗ[ℝ] E} {p : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ}
    {loc : E →ₗ[ℝ] D} {target : D} {err : ℝ}
    {b : Lp ℝ 2 μ} {u : Lp ℝ 2 μ × B}
    (Q : CutoffOperators s j μ grad)
    (L : LocalEnergy grad ((Ω : Set X) ∩ (s.V j : Set X)) V)
    (P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)))

omit [TopologicalSpace.SeparableSpace E] [CompleteSpace E] in
/-- The input about the regularized problems is used only for the
actual cutoff χf, the computed F/(4π) and the chosen regular sublevels. -/
theorem CutoffOperators.exhaustion
    (hpc : SmoothPoincare μ grad) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hu : WeakPoisson (dirichletGraph μ grad Ω) ((2 : ℝ) • b) u)
    (hreg : ∀ v, L.embed v = (Q.cut u).2 →
      Nonempty (SteinData μ n V T w p loc target err ((Ω : Set X) ∩ (s.V j : Set X)) P
        (Q.rhs ((2 : ℝ) • b) u) L.test v)) :
    ∃ d : BoundaryExhaustion μ n V T w p loc target err ((Ω : Set X) ∩ (s.V j : Set X)),
      ∀ᵐ x ∂μ, x ∈ Ω → s.weights.φ j x ≠ 0 → (4 * Real.pi) * d.rhs x = 2 * b x := by
  obtain ⟨v,hv⟩ := L.member μ grad (Q.graph hu.1)
  obtain ⟨q⟩ := hreg v hv
  have hp := local_poincare (μ := μ) inter_subset_left hc hkΩ he grad hpc L.test
    (fun z => (L.embed.norm_map _).symm.trans (congrArg norm (L.agrees z)))
  refine ⟨q.boundary L.dense hp (Q.supported _ _) ?_,Q.agrees_on_weight b u⟩
  intro z
  rw [← L.embed.inner_map_map,hv,L.agrees]
  exact Q.test_equation hu z

end Local

variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Ω]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Ω]
    {I₀ : Type} {c : I₀ → OpenPartialHomeomorph Ω (ANNS.BoxFormStokes.Model r)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)

/-- The local pseudoconvexity hypothesis selects the finite Stein cover.
Demailly I (6.18) supplies the strictly plurisubharmonic exhaustions.
ANNS III.2.99 gives the local Poincaré–Lelong formula once the smooth
tests and divisor integrals are identified on each trivialization.
The conclusion records the metric current identity before
passing to the intersection number. -/
theorem theorem_1_1_of_local_pseudoconvexity (hn : 2 ≤ n)
    (hpc : SmoothPoincare μ grad) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : InteriorRegularity μ Ω h (dirichletGraph μ grad Ω))
    (hk : IsCompact Y) (hy : IsConnected Y) (cover : ∀ x : Ω, ∃ i, x ∈ U i)
    (J : Submodule ℝ (Ω → Piece (H n) 2)) (d : J →ₗ[ℝ] D)
    (hinj : Function.Injective d) (hT : Continuous T)
    (hp : LocallyPseudoconvex n Ω)
    (demailly : ∀ O : TopologicalSpace.Opens X, Oka.Stein.SteinManifold (H n) O n →
      Nonempty (SteinPotential n (O : Set X))) :
    ∃ s : SteinCover n Ω,
    ∃ P : ∀ j, SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X)),
    let w := s.weights
    let j₀ := s.first
    ∀ (W : s.ι → E →ₗ[ℝ] E) (M : HessianPartition D W)
      (Q : ∀ j, CutoffOperators s j μ grad)
      (G : ∀ j, LocalEnergy grad ((Ω : Set X) ∩ (s.V j : Set X)) V),
    (∀ j x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ) →
    (∀ j z, T (W j z) = w.weight μ j₀ j (T z)) →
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
      (_hd : 2 * Fintype.card (Fin n) = r+1) (_hv : N.HasVolume C κ.toBackground ν),
    GeometricPairing μ Ω M κ.toBackground J d T →
    (∀ g : Reference L, ∀ K : Set Ω, IsCompact K → (∀ x ∉ K, g.curvature cover x = 0) →
      ∃ (hg : g.curvature cover ∈ J) (a : E), M.into a = d ⟨g.curvature cover,hg⟩) →
    ∃ m : Kahler.Model C (id : Ω → Ω) ν κ.toBackground (LinearEquiv.refl ℂ (H n)),
    ∃ (g : Reference L) (K : Set Ω) (a : E) (R₀ : m.B),
    IsCompact K ∧ Y ⊆ interior K ∧ (∀ x ∉ K, g.radius cover e x ^ 2 = 1 ∧ g.curvature cover x = 0) ∧
    (∃ hg : g.curvature cover ∈ J, M.into a = d ⟨g.curvature cover,hg⟩) ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω h (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    ∀ TD : m.B →+ ℝ, (∀ i, ∃ F : PL.Frame e i, Nonempty (PL.IntegrationData m TD F)) →
    (∃ t : m.B →+ ℝ, (∀ z, t z = ∫ x, metricLog cover e g x * m.coeff z x ∂ν) ∧
      ∀ v, IsCompact (m.rep.support v) →
        TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) ∧
    ∀ R : (Ω → Piece (H n) 2) →ₗ[ℝ] ℝ,
    (∀ u f, WeakPoisson (dirichletGraph μ grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      SmoothRepresentative μ Ω h u.1 f →
      ∃ hreg : levi (H n) f ∈ J, ∀ j v, (G j).embed v = ((Q j).cut u).2 →
        Nonempty (SteinData μ n V T (W j) (w.weight μ j₀ j) ((M.weight j).comp M.into)
          (M.weight j (d ⟨levi (H n) f,hreg⟩)) (R (w.errorForm j)) ((Ω : Set X) ∩ (s.V j : Set X))
          (P j) ((Q j).rhs ((2 : ℝ) • T ((2 * Real.pi) • a)) u) (G j).test v)) →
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
  obtain ⟨s⟩ := stein_cover hp hkΩ hc.nonempty
  let P := fun j => (demailly (Ω ⊓ s.V j) (s.localStein j)).some
  refine ⟨s,P,?_⟩
  intro w j₀ W M Q G hw ht
  let := h.charted
  let := h.complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro L e κ N hd hv pair lift
  obtain ⟨m,g,K,a,R₀,hK,hY,hout,hg,hR,hclosed,hs,htop⟩ :=
    theorem_1_1_of_kahler (V := V) μ Ω h grad M C hn hpc hc hkΩ he hr hk hy cover J d
      hinj hT hw w j₀ ht e κ N hd hv pair lift
  refine ⟨m,g,K,a,R₀,hK,hY,hout,hg,hR,hclosed,hs,?_⟩
  intro TD hdiv
  have pl := PL.localPL cover e N κ.isKahler hv hdiv
  obtain ⟨t,htest,heq⟩ :=
    equation_2_8 cover e g m TD pl R₀ hR hK (fun x hx => (hout x hx).1)
  refine ⟨⟨t,htest,heq⟩,?_⟩
  intro R hdata
  have hprev := htop TD t heq R (by
    intro u f hu hf
    obtain ⟨hreg,hlocal⟩ := hdata u f hu hf
    choose ex hex using fun j =>
      (Q j).exhaustion (G j) (P j) hpc hc hkΩ he hu (hlocal j)
    exact ⟨hreg,ex,hex⟩)
  obtain ⟨hq,hequiv,hbasis,hflat⟩ := hprev
  refine ⟨hq,hequiv,hbasis,?_,?_⟩
  · intro hz
    obtain ⟨g',hf,_⟩ := hflat hz
    exact ⟨g',hf⟩
  · intro g' hf
    refine ⟨sectionLog_psh h cover e g' hf,metricLog_local cover e g' pl.negligible pl.logarithm,
      ?_,flat_log_current cover e g' m TD pl hf,sectionLog_poles cover e g',
      sectionLog_pluriharmonic cover e g' hf⟩
    filter_upwards [pl.negligible] with x hx
    simp only [sectionLog,ite_eq_right hx,metricLog]

end DivisorNeighborhoods.Trace
