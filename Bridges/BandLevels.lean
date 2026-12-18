module

public import Bridges.LectureModelMatrices
public import Bridges.CenteredBounds

/-!
# Parallel coefficient descriptions of one integration level

The real calculus, the spectral coefficients in arbitrary charts and
the complex matrix traces refer to the same forms. The two potentials
are arbitrary smooth functions. The weight need not be the logarithm
of a section.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Forms Transfer Coefficients MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal


variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [MeasurableSpace X] {p : X → M} {k : Background (H n) M}
    {ν : Measure X} {u f : M → ℝ} {s : ℝ} {χ : ℝ → ℝ}

/-- Each level carries, in particular, the old unit-axis identities in
every chart containing the point, even away from the band. -/
structure ChartValues {B : Type} [Ring B] {D : Calculus B} {I : Integration D}
    {v : Volume I ν (u ∘ p)} (q : Level v (f ∘ p) χ s)
    (k : Background (H n) M) (Hess : X → Fin n → ℝ) : Prop where
  eval : Evaluation q
  bulk : ∀ x, q.bulk x = wFactor (Fin n) * Trace.wedgeCoefficient (Hess x)
  matrices : ∀ x, MatrixValues q x (covariant (k.coeff (p x) (p x))) (hessianMatrix n u (p x))
    (hessianMatrix n f (p x)) (gradientMatrix n f (p x))
  axes : ∀ x y, p x ∈ (chartAt (H n) y).source →
    Nonempty (UnitAxes q x (Hess x)
      (Connection.ddc (localFn (H n) f y) (chartAt (H n) y (p x)))
      (fderiv ℝ (localFn (H n) f y) (chartAt (H n) y (p x))) ((k.length y).size (p x)))

variable [TopologicalSpace X] {r : ℕ}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    [OpensMeasurableSpace X] [IsFiniteMeasure ν] [IsManifold 𝓘(ℂ,H n) ∞ M]

theorem chart_values (m : Kahler.Model C p ν k b) (hn : 2 ≤ n)
    (hu : Regular (H n) p u) (hf : Regular (H n) p f)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    {S : Set X} (hs : IsCompact S)
    (hi : ∀ x, x ∉ S → (f ∘ p) x ≤ s + 1 → levi (H n) u (p x) = 0)
    (ho : Mass.band (f ∘ p) s ⊆ S) :
    ∃ q : Level (m.volume hu) (f ∘ p) χ s, ChartValues q k (leviSpectrum k b hu) := by
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨q,e,hW,hZ,hP⟩ := m.level_of_vanish hf hu hc hχ hs hi ho
  refine ⟨q,e,?_,model_values m hn hu hf q hW hZ hP,?_⟩
  · intro x
    rw [Level.bulk,hW]
    exact m.mass_of_regular hn' hu x
  intro x y hy
  apply (m.reading hu x).axes (q := q) hn' (hu x).real (hf x).real
    (m.ddc hu x) _ _ _ (f := diff (H n) f (p x)) _ (change (H n) (p x) y)
    (k.unit_bound b hy) (Background.line_transport hy _ _ ((hf x).levi_change hy))
  · intro v
    rw [gradEntry,gradEntry,(hf x).diff_change hy,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,Background.change_I hy]
  · rw [hP]; exact m.ddc hf x
  · rw [hW]; exact m.power_eval x _
  · rw [hZ]; exact m.power_eval x _
  · rw [Coefficients.gradient,hP]; exact m.radial hf x

end DivisorNeighborhoods.Lecture
