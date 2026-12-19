module

public import Bridges.TraceBoundaryIntegralV7
public import Bridges.TraceFaceStokesV7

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

open Classical in
/-- The exhaustion is defined only on U. Cap it above the chosen
level to express Uₗ as a strict sublevel of a continuous function on X. -/
def capped (x : X) : ℝ :=
  if x ∈ U then min (P.ρ x) (P.levels l + 1) else P.levels l + 1

omit [MeasurableSpace X] [BorelSpace X] in
theorem capped_continuous : Continuous (capped P l) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have hρ := P.smooth.continuousOn.continuousAt (P.opened.mem_nhds hx)
    apply ContinuousAt.congr (f := fun y => min (P.ρ y) (P.levels l + 1))
      (hρ.min continuousAt_const)
    filter_upwards [P.opened.eventually_mem hx] with y hy
    simp [capped,hy]
  · have ho := (P.compact (P.levels l + 1)).isClosed.isOpen_compl
    apply ContinuousAt.congr (f := fun _ => P.levels l + 1) continuousAt_const
    filter_upwards [ho.eventually_mem
      (show x ∈ (U ∩ {y | P.ρ y ≤ P.levels l + 1})ᶜ from fun h => hx h.1)] with y hy
    by_cases h : y ∈ U
    · have he : P.levels l + 1 ≤ P.ρ y := le_of_not_ge fun hh => hy ⟨h,hh⟩
      simp [capped,h,min_eq_right he]
    · simp [capped,h]

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
theorem capped_strict : {x | capped P l x < P.levels l} = P.sublevel l := by
  ext x
  have h : ¬ P.levels l + 1 < P.levels l := by linarith
  by_cases hx : x ∈ U <;> simp [capped,hx,min_lt_iff,h,SteinPotential.sublevel]

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
theorem capped_compact : IsCompact {x | capped P l x ≤ P.levels l} := by
  have e : {x | capped P l x ≤ P.levels l} = U ∩ {x | P.ρ x ≤ P.levels l} := by
    ext x
    have h : ¬ P.levels l + 1 ≤ P.levels l := by linarith
    by_cases hx : x ∈ U <;> simp [capped,hx,min_le_iff,h]
  rw [e]
  exact P.compact _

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
