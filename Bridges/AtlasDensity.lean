module

public import Bridges.Realization
public import Bridges.Tangential
public import Bridges.ChartVolume

/-!
# Orientation and measure from a top form

Compute the determinant law before choosing an orientation. If the local
values have positive real part, the charts themselves form an oriented
cover. Bounded positive Kähler coefficients on bounded chart targets
then give a finite measure with the required local integration formula.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Forms ANNS ANNS.ChartTangentMaps Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] [ChartedSpace (BoxFormStokes.Model n) X]
    {c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)}
    (C : OrientedAtlasIntegral.OrientedCover c)

open ANNS.BoxFormStokes
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {j : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : E ≃ₗ[ℂ] (ι → ℂ)}
    {k : Background E M}

open ANNS.OrientedAtlasIntegral MeasureTheory

def topIn (p : X → M) (c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n))
    (a : X → Total E) (i : A) (y : BoxFormStokes.Model n) : ℂ :=
  part (n+1) (pull (fderiv ℝ (patch E p (c i) (p ((c i).symm y))) y)
    (a ((c i).symm y))) (frame n)

namespace Domain
variable (U : Domain E c p)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
include U in
theorem compatible (hs : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ,BoxFormStokes.Model n) ∞ X)
    (a : X → Total E) : Compatible c (topIn p c a) := by
  intro i j y hy
  let t := (c i).symm.trans (c j)
  have hp : (c j).symm (t y) = (c i).symm y := (c j).left_inv hy.2
  let w := p ((c i).symm y)
  let g := pull (fderiv ℝ (patch E p (c j) w) (t y)) (a ((c i).symm y))
  have hb : (Pi.basisFun ℝ (Fin (n+1)) : Fin (n+1) → BoxFormStokes.Model n) = frame n := by
    ext r l
    simp [Pi.basisFun_apply,frame]
  have H := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n+1)))
    (part (n+1) g).toAlternatingMap (fderiv ℝ t y).toLinearMap
  rw [hb] at H
  change topIn p c a i y = _ • topIn p c a j (t y)
  rw [topIn,topIn,U.transition hs i j hy,← pull_comp,part_pull,hp]
  exact H

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
include U in
theorem oriented (hs : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ,BoxFormStokes.Model n) ∞ X)
    (hc : ∀ x, ∃ i, x ∈ (c i).source) {a : X → Total E}
    (hpos : ∀ i y, y ∈ (c i).target → 0 < (topIn p c a i y).re) :
    OrientedCover c := by
  refine ⟨hs,hc,?_⟩
  intro i j y hy
  have h₁ := hpos i y hy.1
  have h₂ := hpos j _ ((c j).map_source hy.2)
  rw [U.compatible hs a i j y hy,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h₁
  exact pos_of_mul_pos_left h₁ h₂.le

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem coefficient_eq (a : X → Total E) (i : A) {y : BoxFormStokes.Model n} (hy : y ∈ (c i).target) :
    (U.frames C).coefficient c a i y = topIn p c a i y := by
  change part (n+1) (pull ((U.frames C).tangent (c i) y) (a ((c i).symm y))) _ = _
  rw [U.tangent C i hy]
  rfl

/-- Quantitative chart control sufficient for a finite volume, with no
assumption about the measure on X. -/
structure BoundedVolume (k : Background E M) (p : X → M)
    (c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)) (m : ℕ) : Prop where
  bounds : ∀ i y, y ∈ (c i).target →
    (topIn p c (volumeField k p m) i y).re ∈ Ioo (0 : ℝ) 2
  small : ∀ i, ∃ r : ℝ, ∀ y ∈ (c i).target, ‖y‖ < r

/-- Positivity and compatibility of the Kähler densities in bounded charts.
These are local facts and apply also to the real atlas of X in Theorem 1.1. -/
theorem positive_density (b : E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hp : Continuous p) (hk : k.IsKahler) (hv : BoundedVolume k p c (Fintype.card ι)) :
    PositiveDensity c volume ((U.frames C).coefficient c (volumeField k p (Fintype.card ι))) := by
  let a := volumeField k p (Fintype.card ι)
  let v := (U.frames C).coefficient c a
  have he (i : A) {y} (hy : y ∈ (c i).target) :
      v i y = topIn p c a i y := U.coefficient_eq C a i hy
  have hcont : ∀ i, ContinuousOn (v i) (c i).target :=
    (U.frames C).chart_continuous (U.d_volume C hp hk _)
  have hb (i : A) (y) (hy : y ∈ (c i).target) :
      (v i y).re ∈ Ioo (0 : ℝ) 2 := by rw [he i hy]; exact hv.bounds i y hy
  have h : PositiveDensity c volume v := by
    refine ⟨hcont,?_,fun i y hy => (hb i y hy).1,?_,?_⟩
    · intro i y hy
      have hr := (U.frames C).reference_real C (coframes k b p) hd i hy
      rw [reference_eq] at hr
      exact hr
    · intro i
      obtain ⟨r,hr⟩ := hv.small i
      have hl : volume (c i).target < ⊤ := by
        refine lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := 0) (r := r))
        intro y hy
        simpa only [_root_.Metric.mem_closedBall,dist_zero_right] using (hr y hy).le
      apply (integrableOn_const (C := (2 : ℝ)) hl.ne).mono'
        ((Complex.continuous_re.comp_continuousOn (hcont i)).aestronglyMeasurable
          (c i).open_target.measurableSet)
      filter_upwards [ae_restrict_mem (μ := volume) (c i).open_target.measurableSet] with y hy
      exact (Real.norm_of_nonneg (hb i y hy).1.le).le.trans (hb i y hy).2.le
    · intro i j y hy
      rw [he i hy.1,he j (y := ((c i).symm.trans (c j) y)) ((c j).map_source hy.2),U.compatible C.smooth a i j y hy]
  exact h

variable [MeasurableSpace X] [BorelSpace X] [Fintype A]

theorem exists_volume (b : E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hp : Continuous p) (hk : k.IsKahler) (hv : BoundedVolume k p c (Fintype.card ι)) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧ U.HasVolume C k ν := by
  have h := U.positive_density C b hd hp hk hv
  unfold HasVolume
  rw [show (n+1)/2 = Fintype.card ι by omega]
  exact h.exists_measure C

end Domain
end DivisorNeighborhoods.Kahler
