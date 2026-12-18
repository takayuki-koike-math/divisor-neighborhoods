module

public import Bridges.SublevelMeasure
public import Bridges.DNFS

/-!
# The coefficient of the square as a continuous function on the open set

Read off its value pointwise in a unitary frame. Continuity is proved
from the smooth form, without a choice of continuous eigenvectors.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory Exterior OrientedAtlasIntegral
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] {c : A → OpenPartialHomeomorph X (Box n)}
    {d : B → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] [MeasurableSpace X] {ν ρ : Measure X}
    {k : Background E M} {Ω : Form E M}

variable {u : M → ℝ} {x : X}
open Coefficients
namespace Form

omit [TopologicalSpace X] [MeasurableSpace X] in
theorem field_square (Ω : Form E M) (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u)
    (x : X) :
    Boundary.bulk Ω.toBackground p u (Module.finrank ℂ E) x =
      (Ω.squareCoefficient u (p x) : ℂ) • volumeField Ω.toBackground p (Module.finrank ℂ E) x := by
  let b := (Module.finBasis ℂ E).equivFun
  have hh := square_top (Ω.toBackground.frame b (p x)) (by simpa using hn) (hu x).real
  rw [vol,wFactor,Fintype.card_fin,Background.frame_spec] at hh
  rw [Ω.coefficient_spec (hu x)]
  exact hh

omit [MeasurableSpace X] in
theorem chart_square (Ω : Form E M) (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u)
    (c : A → OpenPartialHomeomorph X (Box n)) (i : A) (y : Box n) :
    topIn p c (Boundary.bulk Ω.toBackground p u (Module.finrank ℂ E)) i y =
      (Ω.squareCoefficient u (p ((c i).symm y)) : ℂ) *
        topIn p c (volumeField Ω.toBackground p (Module.finrank ℂ E)) i y := by
  rw [topIn,topIn,Ω.field_square hn hu,map_smul,map_smul]
  rfl

variable [T2Space X] [SigmaCompactSpace X] [BorelSpace X]

theorem IsVolume.continuous_coefficient (hv : Ω.IsVolume p ν)
    (hp : Continuous p) (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u) :
    Continuous (Ω.squareCoefficient u ∘ p) := by
  obtain ⟨hf,_,n,hd,A,cs,im,c,C,U,h⟩ := hv
  let b := (Module.finBasis ℂ E).equivFun
  have he : 2 * Fintype.card (Fin (Module.finrank ℂ E)) = n+1 := by simpa using hd
  let m := U.model (b := b) C hp Ω.isKahler he h
  let a := m.D.ddc (m.lift u)
  let d := a * (a * m.Ω ^ (Fintype.card (Fin (Module.finrank ℂ E)) - 2))
  have hval : Ω.squareCoefficient u ∘ p = m.coeff d := by
    funext x
    rw [Function.comp_apply,Ω.coefficient_spec (hu x)]
    have h' := m.mass_of_regular (by simpa using hn) hu x
    rw [wFactor,Fintype.card_fin] at h'
    simp only [d,a,Fintype.card_fin]
    exact h'.symm
  rw [hval]
  exact m.continuous d

end Form

namespace Boundary
variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [BorelSpace X]
    [ChartedSpace (Box n) X] [IsManifold 𝓘(ℝ,Box n) ∞ X]
    {t : ℝ} {R : BoundaryDomainCharts c {x | u (p x) ≤ t}} {K : TopologicalSpace.Compacts X}

/-- Formula (4.3) with the boundary exterior integral on the left and
the scalar integral for the Kähler measure on the right. -/
theorem dnfs_integral (U : Domain E c p) (C : OrientedCover c)
    (hv : Ω.IsVolume p ν) (hp : Continuous p)
    (hd : 2 * Module.finrank ℂ E = n+1) (hn : 2 ≤ Module.finrank ℂ E)
    (hq : ∀ i y, y ∈ (c i).target →
      0 < (topIn p c (volumeField Ω.toBackground p (Module.finrank ℂ E)) i y).re)
    (hu : Regular E p u) (hm : Marked c (u ∘ p) t R)
    (hs : ∀ x ∉ K, test Ω.toBackground p u (Module.finrank ℂ E) t x = 0) :
    IntegrableOn (Ω.squareCoefficient u ∘ p) {x | u (p x) < t} ν ∧
    flux U C R Ω.toBackground (Module.finrank ℂ E) K =
      Complex.ofReal (∫ x in {z | u (p z) < t}, Ω.squareCoefficient u (p x) ∂ν) := by
  have : IsFiniteMeasure ν := hv.1
  have hb (x : X) (hx : x ∉ K) (hl : u (p x) < t) : Ω.squareCoefficient u (p x) = 0 := by
    have hd' := (U.frames C).support_derivative C
      (test_derivative U C hp Ω.isKahler hu (Module.finrank ℂ E) t)
    have hK : PointFrames.support (test Ω.toBackground p u (Module.finrank ℂ E) t) ⊆ K :=
      closure_minimal (fun z hz => by_contra fun h => hz (hs z h)) K.isCompact.isClosed
    have hz : testD Ω.toBackground p u (Module.finrank ℂ E) t x = 0 :=
      by_contra fun hn => hx (hK (hd' (subset_closure hn)))
    rw [testD_eq Ω.toBackground hu hl.le] at hz
    obtain ⟨i,hi⟩ := C.covers x
    have hzero : topIn p c (bulk Ω.toBackground p u (Module.finrank ℂ E)) i (c i x) = 0 := by
      rw [topIn,(c i).left_inv hi,hz,map_zero,map_zero]
      rfl
    rw [Ω.chart_square hn hu,(c i).left_inv hi] at hzero
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (fun he =>
      (hq i _ ((c i).map_source hi)).ne (by rw [he]; rfl)))
  have hf : Continuous (u ∘ p) :=
    continuous_iff_continuousAt.mpr fun x => (hu x).continuous.comp hp.continuousAt
  have hc := hv.continuous_coefficient hp hn hu
  let g := fun x => (Ω.squareCoefficient u (p x) : ℂ)
  obtain ⟨hi,he⟩ := strict_measure C (hv.on_charts C U hp hd hq)
    (U.continuous_volume C hp Ω.isKahler _) hf
    (show Continuous g from Complex.continuous_ofReal.comp hc)
    (K := K) (t := t) (fun x h hx => by simp [g,hb x h hx]) _
    (fun i y _ => Ω.chart_square hn hu c i y)
  refine ⟨hi.re,?_⟩
  rw [flux,dnfs_bulk U C hp Ω.isKahler hu hm hs,he]
  exact integral_ofReal (μ := ν.restrict {z | u (p z) < t})
    (𝕜 := ℂ) (f := Ω.squareCoefficient u ∘ p)

end Boundary
end DivisorNeighborhoods.Kahler
