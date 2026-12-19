module

public import Bridges.TraceBoundaryIntegralV7
public import Bridges.TraceFaceStokesV7
public import Bridges.TraceLevelFunctionV7

/-!
# Boundary coordinates on the regular levels of the Stein exhaustion
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

open Coefficients Forms

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}

variable {U : Set X} (P : SteinPotential n U) (l : ℕ)

/-- The inputs are the adapted real charts with their volume density and
the pointwise coordinate descriptions of the two exterior derivatives.
No solution, error form, surface measure or integral identity occurs here. -/
structure LevelCharts (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))
    (P : SteinPotential n U) (l : ℕ) where
  atlas : Faces.Charts r μ (capped P l) (P.levels l)
  topC : frontier (P.sublevel l) → Total (H n) →+ ℝ
  exterior : ∀ w, atlas.Reads (m.coeff (m.D.d w)) (outward m P l w)
  conjugate : ∀ w, atlas.Reads (m.coeff (m.D.dc w)) (fun x => topC x (m.ev x.val w))

variable {P l}

/-- ANNS Stokes gives both integration rules with the same surface
measure and the normalizing factor of Bω. -/
theorem LevelCharts.integration (D : LevelCharts m P l) :
    Nonempty (BoundaryIntegration m P l) := by
  obtain ⟨σ,hσ⟩ := D.atlas.stokes (capped_continuous P l) (capped_strict P l)
    (capped_compact P l)
  let c := ENNReal.ofReal (((n-2).factorial : ℝ)⁻¹)
  have hi (a : m.B) (g : frontier (P.sublevel l) → ℝ) (hg : D.atlas.Reads (m.coeff a) g) :
      bulk m (P.compactly_contained l).1 a = ∫ x, g x ∂(c • σ) := by
    rw [bulk_apply,integral_div,hσ (m.coeff a) g (m.continuous a) hg,integral_smul_measure]
    unfold c
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n-2).factorial : ℝ)⁻¹),smul_eq_mul,
      div_eq_mul_inv,mul_comm]
  exact ⟨⟨c • σ,D.topC,fun w => hi _ _ (D.exterior w),fun w => hi _ _ (D.conjugate w)⟩⟩

end DivisorNeighborhoods.Trace.Tensor
