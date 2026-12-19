module

public import Bridges.TraceMultipliersV7
public import Bridges.TraceDivisorV7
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

/-- Local conclusion of the interior regularity theorem cited in
Lemma 2.1. Neither a global choice of values nor consistency of
representatives on overlaps is requested. -/
def LocalInteriorRegularity (S : Submodule ℝ (Lp ℝ 2 μ × B)) : Prop :=
  letI := h.charted
  ∀ b, (∃ f, SmoothRepresentative μ Ω h b f) →
    ∀ u, WeakPoisson S b u → ∀ x : Ω, ∃ (U : Set Ω) (g : Ω → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g U ∧
      ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, (⟨y,hy⟩ : Ω) ∈ U → u.1 y = g ⟨y,hy⟩

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem LocalInteriorRegularity.global [T2Space X] [SecondCountableTopology X]
    {S : Submodule ℝ (Lp ℝ 2 μ × B)} (hr : LocalInteriorRegularity μ Ω h S) :
    InteriorRegularity μ Ω h S := by
  let := h.charted
  let := h.complex ∞
  let := Gluing.real_manifold (H n) Ω
  let : LocallyCompactSpace Ω := ChartedSpace.locallyCompactSpace (H n) Ω
  intro b hb u hu
  choose U g ho hx hs he using hr b hb u hu
  obtain ⟨s,hs₀,hcov⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (ho x).mem_nhds (hx x))
  let : Countable s := hs₀.to_subtype
  have cover : (univ : Set Ω) ⊆ ⋃ i : s, U i := by
    intro x _
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃ i ∈ s, U i)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H n) isClosed_univ
    (fun i : s => U i) (fun i => ho i) cover
  refine ⟨fun x => ∑ᶠ i : s, ρ i x • g i x,?_,?_⟩
  · intro x
    apply ρ.contMDiffAt_finsum (g := fun i : s => g i) (n := ⊤)
    exact fun i hi => (hs i).contMDiffAt ((ho i).mem_nhds (hρ i hi))
  · have hall : ∀ᵐ y ∂μ, ∀ i : s, ∀ hy : y ∈ Ω,
        (⟨y,hy⟩ : Ω) ∈ U i → u.1 y = g i ⟨y,hy⟩ :=
      ae_all_iff.mpr fun i => he i
    filter_upwards [hall] with y hy
    intro hΩ
    let x : Ω := ⟨y,hΩ⟩
    calc
      u.1 y = ∑ᶠ i : s, ρ i x • u.1 y := by
        rw [← finsum_smul,ρ.sum_eq_one (mem_univ x),one_smul]
      _ = _ := by
        apply finsum_congr
        intro i
        by_cases hzero : ρ i x = 0
        · simp [x] at hzero
          simp [x,hzero]
        rw [hy i hΩ (hρ i (subset_tsupport _ hzero))]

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

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {rX : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model rX) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model rX) ∞ X]
    {IX : Type} {cX : IX → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model rX)}
    {CX : ANNS.OrientedAtlasIntegral.OrientedCover cX}
    {kX : Kahler.Background (H n) X}
    {mX : Kahler.Model CX (id : X → X) μ kX (LinearEquiv.refl ℂ (H n))}

/-- The local pseudoconvexity hypothesis selects the finite Stein cover.
The ambient frame and compact Stokes give all the cutoff operators.
Demailly I (6.18) supplies the strictly plurisubharmonic exhaustions.
ANNS III.2.99 constructs the local divisor integrals from sources for
the active components. Given the smooth test decompositions, the
conclusion identifies the global action on every trivialization and
records the metric current identity before passing to the intersection
number. -/
theorem theorem_1_1_of_local_pseudoconvexity (F : MetricFrame mX Z) (hn : 2 ≤ n)
    (hpc : SmoothPoincare μ F.grad) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : LocalInteriorRegularity μ Ω h (dirichletGraph μ F.grad Ω))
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
    let Q := F.operators s
    ∀ (W : s.ι → E →ₗ[ℝ] E) (M : HessianPartition D W)
      (G : ∀ j, LocalEnergy F.grad ((Ω : Set X) ∩ (s.V j : Set X)) V),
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
    ∀ _hdiv : ∀ i, Nonempty (PL.LocalData m (PL.frame h e i)),
    ∃ TD : m.B →+ ℝ, (∀ i, Nonempty (PL.IntegrationData m TD (PL.frame h e i))) ∧
    (∃ t : m.B →+ ℝ, (∀ z, t z = ∫ x, metricLog cover e g x * m.coeff z x ∂ν) ∧
      ∀ v, IsCompact (m.rep.support v) →
        TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) ∧
    ∀ R : (Ω → Piece (H n) 2) →ₗ[ℝ] ℝ,
    (∀ u f, WeakPoisson (dirichletGraph μ F.grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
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
  intro w j₀ Q W M G hw ht
  let := h.charted
  let := h.complex ∞
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro ν
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  intro L e κ N hd hv pair lift
  obtain ⟨m,g,K,a,R₀,hK,hY,hout,hg,hR,hclosed,hs,htop⟩ :=
    theorem_1_1_of_kahler (V := V) μ Ω h F.grad M C hn hpc hc hkΩ he
      (hr.global μ Ω h) hk hy cover J d
      hinj hT hw w j₀ ht e κ N hd hv pair lift
  refine ⟨m,g,K,a,R₀,hK,hY,hout,hg,hR,hclosed,hs,?_⟩
  intro hdiv
  obtain ⟨TD,hact,pl⟩ := PL.divisor h cover e g m N κ.isKahler hv R₀ hR hK
    (fun x hx => (hout x hx).1) hdiv
  obtain ⟨t,htest,heq⟩ :=
    equation_2_8 cover e g m TD pl R₀ hR hK (fun x hx => (hout x hx).1)
  refine ⟨TD,hact,⟨t,htest,heq⟩,?_⟩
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
