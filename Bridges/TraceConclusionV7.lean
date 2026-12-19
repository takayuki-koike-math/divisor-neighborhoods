module

public import Bridges.TracePoissonV7
public import Bridges.TraceStokesV7
public import Bridges.TraceLogV7

/-!
# Theorem 1.1 after the current and Poisson steps of §2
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
    {E ι D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] Lp ℝ 2 μ} {W : ι → E →ₗ[ℝ] E}
    {P : ι → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ} (M : HessianPartition D W)

variable {Energy : ι → Type*} [∀ j, NormedAddCommGroup (Energy j)]
    [∀ j, InnerProductSpace ℝ (Energy j)]

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [T2Space Z] [SigmaCompactSpace Z] {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Z]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Z]
    {I₀ : Type} {c : I₀ → OpenPartialHomeomorph Z (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : Z → Ω} {ν : Measure Z} [IsFiniteMeasure ν]

/-- Use the closed realization of the initial curvature, (2.8) and
the L² interpretation of (2.2). Derive both equations in (2.9) and
construct the Poisson solution. In the equality case the flat metric
also yields the extended plurisubharmonic logarithm. -/
theorem theorem_1_1_of_currents (hn : 2 ≤ n)
    (hpc : SmoothPoincare μ grad) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : InteriorRegularity μ Ω h (dirichletGraph μ grad Ω))
    (hk : IsCompact Y) (hy : IsConnected Y) (cover : ∀ x : Ω, ∃ i, x ∈ U i)
    (J : Submodule ℝ (Ω → Piece (H n) 2)) (d : J →ₗ[ℝ] D)
    (hinj : Function.Injective d) (hT : Continuous T)
    (hw : ∀ j x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ)
    (hp : ∀ j x y, ⟪P j x,y⟫_ℝ = ⟪x,P j y⟫_ℝ)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (ht : ∀ j z, T (W j z) = P j (T z))
    (err : B → ι → ℝ) (hδ : ∀ z, ∑ j, err z j = 0) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
      (e : Equations Y L) (g : Reference L) (hg : g.curvature cover ∈ J)
      (a : E), M.into a = d ⟨g.curvature cover,hg⟩ →
    (∃ b, SmoothRepresentative μ Ω h (T a) b) →
    ∀ {k : Background (H n) Ω} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
      (m : Kahler.Model C p ν k b) (R₀ : m.B),
    (∀ x, m.ev x R₀ = put (g.curvature cover (p x))) → m.D.d R₀ = 0 →
    ∀ K : Set Z, IsCompact K → (∀ x ∉ K, g.curvature cover (p x) = 0) →
    ∀ TD t : m.B →+ ℝ,
    (∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (R₀ * v) = t (m.D.ddc v)) →
    (∀ (β : J) (z : E), M.into z = d β → (∀ x, Real11 (β.val x)) →
      mixed T a z = ∫ x, traceIntegrand k b (g.curvature cover) β.val (p x) ∂ν) →
    (∀ u f, WeakPoisson (dirichletGraph μ grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      SmoothRepresentative μ Ω h u.1 f →
      ∃ (hreg : levi (H n) f ∈ J) (ex : ∀ j, LocalDirichlet (Energy j) T (W j) (P j)
        ((M.weight j).comp M.into) (M.weight j (d ⟨levi (H n) f,hreg⟩)) (err u.2 j)),
        ∀ j, (4 * Real.pi) • P j (ex j).rhs = (2 : ℝ) • P j (T ((2 * Real.pi) • a))) →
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
  intro L e g hg a ha hs k b m R₀ hv hd K hK hvan TD t pl pairing hloc
  obtain ⟨hq,hm⟩ := equation_2_9 m M J d T hn _ hg (g.curvature_real cover) a ha
    R₀ hv hd hK hvan TD t pl pairing
  obtain ⟨h₁,h₂,h₃⟩ := theorem_1_1_of_poisson μ Ω h grad M hpc hc hkΩ he hr hk hy cover J d
    hinj hT hw hp hP ht err hδ _ e g hg a ha hs hq hm hloc
  refine ⟨h₁,h₂,h₃,fun hzero => ?_⟩
  obtain ⟨g',hg'⟩ := (unitary_iff_flat_metric cover).mp (h₂.mp hzero)
  exact ⟨g',hg',sectionLog_psh h cover e g' hg',sectionLog_poles cover e g',
    sectionLog_pluriharmonic cover e g' hg'⟩

end DivisorNeighborhoods.Trace
