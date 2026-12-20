module

public import Bridges.TracePartitionV7
public import Bridges.TraceBoundaryV7

/-!
# Theorem 1.1 from the Kähler form and its real volume charts
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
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
    {E V ι D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι]
    [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] Lp ℝ 2 μ} {W : ι → E →ₗ[ℝ] E}
    (M : HessianPartition D W)


/-- The two pointwise interpretations of the Hilbert data in the proof.
The ambient L² functions are zero extensions. The norm on real
(1,1)-forms uses the contraction by the inverse Kähler metric. -/
structure GeometricPairing [ChartedSpace (H n) Ω] (k : Background (H n) Ω)
    (J : Submodule ℝ (Ω → Piece (H n) 2)) (d : J →ₗ[ℝ] D)
    (T : E →ₗ[ℝ] Lp ℝ 2 μ) : Prop where
  scalar : ∀ (α : J) (a : E), M.into a = d α → (∀ x, Real11 (α.val x)) →
    ⇑(T a) =ᵐ[μ] extendScalar Ω (curvatureTrace k α.val)
  tensor : ∀ (α β : J) (a z : E), M.into a = d α → M.into z = d β →
    (∀ x, Real11 (α.val x)) → (∀ x, Real11 (β.val x)) →
    let f := extendScalar Ω (tensorPair k α.val β.val)
    Integrable f μ ∧ ⟪a,z⟫_ℝ = ∫ x, f x ∂μ

/-- The local hypotheses used before passing to the limit in Lemma 2.3.
Each smooth approximant has boundary Stokes data. The union of the
Dirichlet subspaces need not be assumed dense. -/
structure BoundaryExhaustion (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t : E →ₗ[ℝ] Lp ℝ 2 μ) (w : E →ₗ[ℝ] E) (p : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (loc : E →ₗ[ℝ] D) (H : D) (err : ℝ) (U : Set X) where
  s : ℕ → Set X
  opened : ∀ k, IsOpen (s k)
  nested : Monotone s
  exhaust : ⋃ k, s k = U
  rhs : Lp ℝ 2 μ
  supported : rhs ∈ zeroExtensions μ (⋃ k, s k)
  S : ℕ → Submodule ℝ V
  inclusion : Monotone S
  complete : ∀ k, CompleteSpace (S k)
  tests : Type
  grad : tests → V
  dense : DenseRange grad
  support : tests → Set X
  compact : ∀ j, IsCompact (support j) ∧ support j ⊆ ⋃ k, s k
  inside : ∀ j k, support j ⊆ s k → grad j ∈ S k
  u : V
  load : V →L[ℝ] ℝ
  equation : ∀ z, ⟪u,z⟫_ℝ = -load z
  test : Set E
  K : E → Set X
  compactTests : ∀ j ∈ test, IsCompact (K j) ∧ K j ⊆ ⋃ k, s k
  pairing : E → V →L[ℝ] ℝ
  identify : ∀ Z, (∀ j ∈ test, ⟪Z,j⟫_ℝ = pairing j u) → loc Z = H
  error : V →L[ℝ] V →L[ℝ] ℝ
  limit : error u u = err
  smooth : ∀ k (v : S k), (∀ z : S k, ⟪v,z⟫_ℝ = -load (z : V)) →
    ∃ A : E, ⇑(t A) =ᵐ[μ] (s k).indicator rhs ∧
      Nonempty (SmoothDirichlet n (square t A) (‖p (t A)‖ ^ 2 - ‖w A‖ ^ 2) (error v v)) ∧
      ∀ j ∈ test, K j ⊆ s k → ⟪A,j⟫_ℝ = pairing j v

namespace BoundaryExhaustion

variable {μ} {t : E →ₗ[ℝ] Lp ℝ 2 μ} {w : E →ₗ[ℝ] E} {p : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ}
    {loc : E →ₗ[ℝ] D} {H₀ : D} {err : ℝ} {O : Set X}

def dirichlet (q : BoundaryExhaustion μ n V t w p loc H₀ err O) (hn : 2 ≤ n) :
    LocalDirichlet V t w p loc H₀ err :=
  LocalDirichlet.of_boundary hn t w p loc H₀ err q.s q.opened q.nested q.rhs q.supported
    q.S q.inclusion (dense_dirichlet_exhaustion q.opened q.nested q.S q.grad q.dense
      q.support q.compact q.inside) q.complete q.u q.load q.equation q.test q.K q.compactTests
    q.pairing q.identify q.error q.limit q.smooth

omit [IsFiniteMeasureOnCompacts μ] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [TopologicalSpace.SeparableSpace E] [CompleteSpace E] in
theorem weighted_rhs {V₀ : ι → Set X} (φ : LocalWeights n Ω V₀) (j₀ j : ι)
    (q : BoundaryExhaustion μ n V t w p loc H₀ err ((Ω : Set X) ∩ V₀ j))
    (b : Lp ℝ 2 μ) (hb : ∀ᵐ x ∂μ, x ∉ Ω → b x = 0)
    (eq : ∀ᵐ x ∂μ, x ∈ Ω → φ.φ j x ≠ 0 → (4 * Real.pi) * q.rhs x = 2 * b x) :
    (4 * Real.pi) • φ.weight μ j₀ j q.rhs = (2 : ℝ) • φ.weight μ j₀ j b := by
  have hs : ∀ᵐ x ∂μ, x ∉ ⋃ k, q.s k → q.rhs x = 0 := q.supported
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (4 * Real.pi) (φ.weight μ j₀ j q.rhs),
    Lp.coeFn_smul (2 : ℝ) (φ.weight μ j₀ j b),φ.weight_ae μ j₀ j q.rhs,
    φ.weight_ae μ j₀ j b,hs,hb,eq] with x h₁ h₂ hu hv hx hy he
  rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,hu,hv,smul_eq_mul,smul_eq_mul]
  by_cases ho : x ∈ Ω
  · rw [φ.root_on j₀ j ho]
    by_cases hz : φ.φ j x = 0
    · simp [hz]
    · rw [mul_left_comm,he ho hz,mul_left_comm]
  · rw [q.exhaust] at hx
    rw [hx (fun h => ho h.1),hy ho]
    simp

end BoundaryExhaustion


variable {Energy : ι → Type*} [∀ j, NormedAddCommGroup (Energy j)]
    [∀ j, InnerProductSpace ℝ (Energy j)]

variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Ω]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Ω]
    {I₀ : Type} {c : I₀ → OpenPartialHomeomorph Ω (ANNS.BoxFormStokes.Model r)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)

/-- The initial metric and its closed curvature form are constructed
here. The current formula, scalar and tensor L² identifications and
the analytic inputs of Lemmas 2.1–2.3 are still explicit. -/
theorem theorem_1_1_of_kahler (hn : 2 ≤ n)
    (hpc : SmoothPoincare μ grad) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : InteriorRegularity μ Ω h (dirichletGraph μ grad Ω))
    (hk : IsCompact Y) (hy : IsConnected Y) (cover : ∀ x : Ω, ∃ i, x ∈ U i)
    (J : Submodule ℝ (Ω → Piece (H n) 2)) (d : J →ₗ[ℝ] D)
    (hinj : Function.Injective d) (hT : Continuous T)
    (hw : ∀ j x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ)
    {V₀ : ι → Set X} (w : LocalWeights n Ω V₀) (j₀ : ι)
    (ht : ∀ j z, T (W j z) = w.weight μ j₀ j (T z)) :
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
    (∀ v : ((N.frames C).pair C).forms,
      ∃ w : m.B, (∀ x, m.ev x w = v.val x) ∧
        ∀ x, m.ev x (m.D.d w) = (((N.frames C).pair C).calculus.d v).val x) ∧
    ∃ (g : Reference L) (K : Set Ω) (a : E) (R₀ : m.B),
    IsCompact K ∧ Y ⊆ interior K ∧ (∀ x ∉ K, g.radius cover e x ^ 2 = 1 ∧ g.curvature cover x = 0) ∧
    (∃ hg : g.curvature cover ∈ J, M.into a = d ⟨g.curvature cover,hg⟩) ∧
    (∀ x, m.ev x R₀ = put (g.curvature cover x)) ∧ m.D.d R₀ = 0 ∧
    SmoothRepresentative μ Ω h (T a) (curvatureTrace κ.toBackground (g.curvature cover)) ∧
    (∀ x v, part (2*n) v = 0 → m.top x v = 0) ∧
    (∀ v, (N.frames C).Derivative c (fun x => m.ev x v) (fun x => m.ev x (m.D.d v))) ∧
    (∀ v, (N.frames C).Derivative c (turn Ω (H n) (fun x => m.ev x v))
      (Kahler.scale • turn Ω (H n) (fun x => m.ev x (m.D.dc v)))) ∧
    ∀ TD t : m.B →+ ℝ,
    (∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) →
    ∀ err : B → ι → ℝ, (∀ z, ∑ j, err z j = 0) →
    (∀ u f, WeakPoisson (dirichletGraph μ grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      SmoothRepresentative μ Ω h u.1 f →
      ∃ (hreg : levi (H n) f ∈ J) (ex : ∀ j, BoundaryExhaustion μ n (Energy j) T (W j) (w.weight μ j₀ j)
        ((M.weight j).comp M.into) (M.weight j (d ⟨levi (H n) f,hreg⟩)) (err u.2 j)
          ((Ω : Set X) ∩ V₀ j)),
        ∀ j, ∀ᵐ x ∂μ, x ∈ Ω → w.φ j x ≠ 0 →
          (4 * Real.pi) * (ex j).rhs x = 2 * T ((2 * Real.pi) • a) x) →
    let q := TD (R₀ * m.Ω ^ (n-2)) / (n-2).factorial
    q ≤ 0 ∧ (q = 0 ↔ Nonempty (UnitaryFrames L)) ∧
      (q = 0 → (𝓝ˢ Y).HasBasis (fun O : Set Ω => IsOpen O ∧ IsConnected O ∧ Y ⊆ O ∧
        IsCompact (closure O) ∧ IsCompact (frontier O) ∧
        SmoothHypersurface A (frontier O) ∧ LeviLeaf.Flat A (frontier O)) id) ∧
      (q = 0 → ∃ g' : Reference L, (∀ x, g'.curvature cover x = 0) ∧
        ExtendedPSH h (sectionLog cover e g') ∧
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
  intro L e κ N hd hv pair lift
  let b := LinearEquiv.refl ℂ (H n)
  let m := N.model (b := b) C continuous_id κ.isKahler hd hv
  obtain ⟨g,K,hK,hY,hout⟩ := initial_metric cover e hk
  have hvan : ∀ x ∉ K, g.curvature cover x = 0 := fun x hx => (hout x hx).2
  obtain ⟨hg,a,ha⟩ := lift g K hK hvan
  obtain ⟨R₀,hR,hclosed⟩ :=
    N.realize_curvature (b := b) C continuous_id cover g κ.isKahler hd hv
  have hta := pair.scalar ⟨g.curvature cover,hg⟩ a ha (g.curvature_real cover)
  have hs : SmoothRepresentative μ Ω h (T a) (curvatureTrace κ.toBackground (g.curvature cover)) := by
    refine ⟨curvatureTrace_smooth cover g κ.toBackground (by omega) κ.isKahler,?_⟩
    filter_upwards [hta] with x hx
    intro hΩ
    exact hx.trans (dite_eq_left hΩ)
  have htop (x : Ω) (v : Total (H n)) (hz : part (2*n) v = 0) : m.top x v = 0 := by
    rw [show 2*n = r+1 by simpa only [Fintype.card_fin] using hd] at hz
    let u := (N.frames C).pointBasis x
    change part (r+1) v u / part (r+1) (Kahler.vol (κ.toBackground.frame b x)) u = 0
    rw [hz]
    exact zero_div _
  refine ⟨m,fun v => ⟨v,fun _ => rfl,fun _ => rfl⟩,g,K,a,R₀,hK,hY,hout,⟨hg,ha⟩,hR,hclosed,hs,htop,
    fun v => ((N.frames C).pair C).d_spec v,fun v => ((N.frames C).pair C).c_spec v,?_⟩
  intro TD t pl err hδ localData
  have hb : ∀ᵐ x ∂μ, x ∉ Ω → T ((2 * Real.pi) • a) x = 0 := by
    rw [map_smul]
    filter_upwards [hta,Lp.coeFn_smul (2 * Real.pi) (T a)] with x hx heq
    intro hy'
    rw [heq,Pi.smul_apply,hx,extendScalar,dite_eq_right hy',smul_zero]
  refine theorem_1_1_of_currents (Energy := Energy) μ Ω h grad M hn hpc hc hkΩ he hr hk hy cover J d
    hinj hT hw (w.weight_symmetric μ j₀) (w.weight_squares μ j₀) ht err hδ
    e g hg a ha ⟨_,hs⟩ m R₀ hR hclosed K hK hvan TD t pl ?_ ?_
  · intro β z hz hβ
    obtain ⟨hi,heq⟩ := pair.tensor ⟨g.curvature cover,hg⟩ β a z ha hz (g.curvature_real cover) hβ
    exact mixed_of_L2 μ Ω κ.toBackground T b _ _ (g.curvature_real cover) a z hta
      (pair.scalar β z hz hβ) hi heq
  · intro u f hu hf
    obtain ⟨hreg,ex,eq⟩ := localData u f hu hf
    exact ⟨hreg,fun j => (ex j).dirichlet hn,
      fun j => BoundaryExhaustion.weighted_rhs Ω w j₀ j (ex j) _ hb (eq j)⟩

end DivisorNeighborhoods.Trace
