module

public import Bridges.LectureMatrixStokes
public import Bridges.Geometric

/-!
# Matrix values in the geometric construction of the levels

Read the bulk and all seven band coefficients on the level produced
by the compact support argument. The matrices are calculated from the
same real functions used to construct the forms.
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

open Forms Transfer Coefficients MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (H n) M]

/-- The rank-one matrix of the differential of the weight. -/
def gradientMatrix (n : ℕ) [ChartedSpace (H n) M] (f : M → ℝ) (y : M) : Mat n :=
  let ξ := gradientVector (diff (H n) f y)
  ((8 * Real.pi)⁻¹ : ℝ) • Matrix.vecMulVec ξ (star ξ)

/-- The normalized Wirtinger matrix in the point chart. -/
def hessianMatrix (n : ℕ) [ChartedSpace (H n) M] (f : M → ℝ) (y : M) : Mat n :=
  (2 * (Real.pi : ℂ))⁻¹ • complexHessian n f y

theorem hessian_covariant {u : M → ℝ} {y : M} (hu : SmoothAt (H n) u y) :
    covariant (levi (H n) u y) = hessianMatrix n u y :=
  (covariant_levi hu.two).trans (levi_matrix _ _)

variable [TopologicalSpace X] [MeasurableSpace X] {r : ℕ}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : X → M} {ν : Measure X} {k : Background (H n) M} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    [OpensMeasurableSpace X] [IsFiniteMeasure ν] {u f : M → ℝ} {s : ℝ} {χ : ℝ → ℝ}

theorem model_values (m : Kahler.Model C p ν k b) (hn : 2 ≤ n)
    (hu : Regular (H n) p u) (hf : Regular (H n) p f)
    (q : Level (m.volume hu) (f ∘ p) χ s)
    (hW : q.W = m.Ω ^ (Fintype.card (Fin n) - 2))
    (hZ : q.Z = m.Ω ^ (Fintype.card (Fin n) - 1)) (hP : q.P = m.lift f) (x : X) :
    MatrixValues q x (covariant (k.coeff (p x) (p x))) (hessianMatrix n u (p x))
      (hessianMatrix n f (p x)) (gradientMatrix n f (p x)) := by
  let d := k.frame b (p x)
  have hw : m.ev x q.W = put (Kahler.omega d) ^ (n-2) := by
    rw [hW, Fintype.card_fin, m.power_eval]
  have hz : m.ev x q.Z = put (Kahler.omega d) ^ (n-1) := by
    rw [hZ, Fintype.card_fin, m.power_eval]
  have hp : m.ev x (m.D.ddc q.P) = put (levi (H n) f (p x)) := by rw [hP, m.ddc hf]
  have hg : m.ev x (Coefficients.gradient q) = put (Kahler.radialForm (diff (H n) f (p x))) := by
    rw [Coefficients.gradient, hP]
    exact m.radial hf x
  have e := matrix_values (m.reading hu x) hn (m.ddc hu x) (hu x).real hp (hf x).real hg hw hz
  rw [Background.frame_spec, hessian_covariant (hu x), hessian_covariant (hf x),
    radial_matrix] at e
  exact e

theorem model_integrations (m : Kahler.Model C p ν k b) (hn : 2 ≤ n)
    (hu : Regular (H n) p u) (hf : Regular (H n) p f)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    {S : Set X} (hs : IsCompact S)
    (hi : ∀ x, x ∉ S → (f ∘ p) x ≤ s + 1 → levi (H n) u (p x) = 0)
    (ho : Mass.band (f ∘ p) s ⊆ S) :
    MatrixIntegrations ν (u ∘ p) (f ∘ p) χ s
      (fun x => covariant (k.coeff (p x) (p x))) (hessianMatrix n u ∘ p)
      (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  obtain ⟨q,e,hW,hZ,hP⟩ := m.level_of_vanish hf hu hc hχ hs hi ho
  exact matrix_integrations e (model_values m hn hu hf q hW hZ hP)

end DivisorNeighborhoods.Lecture
