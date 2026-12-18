module

public import Bridges.LectureLines

/-!
# Top coefficients from circular means

Take the same radius on all lines through a point and divide the
mean-value increments by π r². With axes diagonalizing the first
form the limit of the ordered mixed products gives the density of
the actual mixed wedge. The result uses the Kähler volume ωⁿ/n!.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry Bidegree OneOne
open Kahler Filter Coefficients Complex
open scoped Topology ContDiff ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {n : ℕ} {A : Mat n} {f g : H n → ℝ} {z : H n}

def meanEntry (f : H n → ℝ) (z v : H n) (r : ℝ) :=
  (Real.circleAverage (f ∘ Disc.line z v) 0 r - f z) / r^2 / Real.pi

theorem limit_meanEntry (hf : ContDiffAt ℝ 2 f z) (v : H n) :
    Tendsto (meanEntry f z v) (𝓝[>] 0) (𝓝 (thetaEntry (Connection.ddc f z) v)) := by
  have he : Disc.line z v 0 = z := by simp [Disc.line]
  have ht := Disc.levi_as_average (u := f) (γ := Disc.line z v) (z := 0)
    (by rwa [he]) (Disc.line_analytic z v _ trivial)
  rw [Disc.line_deriv,he,levi_diagonal hf] at ht
  have hl := ht.div_const Real.pi
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero] at hl
  exact hl

theorem limit_eigen (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) (i : Fin n) :
    Tendsto (meanEntry f z (eigenAxes ha hf i)) (𝓝[>] 0) (𝓝 (eigen ha hf i)) := by
  have he : thetaEntry (Connection.ddc f z) (eigenAxes ha hf i) = eigen ha hf i :=
    (ddc_real hf).eigen_line (frame ha) i
  rw [← he]
  exact limit_meanEntry hf _

theorem limit_pair {l : Filter ℝ}
    {x y : ℝ → Fin n → ℝ} {a b : Fin n → ℝ}
    (hf : ∀ i, Tendsto (fun r => x r i) l (𝓝 (a i)))
    (hg : ∀ j, Tendsto (fun r => y r j) l (𝓝 (b j))) :
    Tendsto (fun r => Coefficients.pair (x r) (y r)) l (𝓝 (Coefficients.pair a b)) := by
  unfold Coefficients.pair
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ fun j _ => ?_)
  by_cases he : i = j
  · simp only [he,ite_true]
    exact tendsto_const_nhds
  simp only [he,ite_false]
  exact (hf i).mul (hg j)

def sample (f : H n → ℝ) (z : H n) (b : Fin n → H n) (r : ℝ) (i : Fin n) :=
  meanEntry f z (b i) r

theorem trace_by_means (hn : 1 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :
    Tendsto (fun r => ((n-1).factorial : ℝ) * ∑ i, sample f z (eigenAxes ha hf) r i)
      (𝓝[>] 0) (𝓝 (density n (complexLevi f z * ppForm singleRow A ^ (n-1)) / A.det).re) := by
  rw [density_eq ha (trace_identity hn ha hf),mul_div_cancel_right₀ _ ha.det_pos.ne',
    ← ofReal_sum,← ofReal_natCast,← ofReal_mul,ofReal_re]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => limit_eigen ha hf i)

theorem mixed_by_means (hn : 2 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    let b := eigenAxes ha hf
    Tendsto (fun r => ((n-2).factorial : ℝ) * Coefficients.pair (sample f z b r) (sample g z b r))
      (𝓝[>] 0) (𝓝 (density n (complexLevi g z * (complexLevi f z *
        ppForm singleRow A ^ (n-2))) / A.det).re) := by
  intro b
  rw [density_eq ha (mixed_identity hn ha hf hg),mul_div_cancel_right₀ _ ha.det_pos.ne',
    ← ofReal_natCast,← ofReal_mul,ofReal_re]
  exact tendsto_const_nhds.mul (limit_pair (limit_eigen ha hf)
    (fun j => limit_meanEntry hg (b j)))

theorem square_by_means (hn : 2 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :
    let b := eigenAxes ha hf
    Tendsto (fun r => ((n-2).factorial : ℝ) * Trace.wedgeCoefficient (sample f z b r))
      (𝓝[>] 0) (𝓝 (density n (complexLevi f z ^ 2 *
        ppForm singleRow A ^ (n-2)) / A.det).re) := by
  rw [sq,mul_assoc]
  exact mixed_by_means hn ha hf hf

variable {X : Type} [TopologicalSpace X] {B : ComplexGeometry.Atlas X}
    {h : B.Pure n} (a : Fundamental.Metric h) {u : X → ℝ} {U : Set X}
    {c : OpenPartialHomeomorph X (H n)}

open scoped Manifold

/-- In every admitted chart this limit computes the very same scalar
which is integrated in Lemma 4.2. -/
theorem chart_mean (hn : 2 ≤ n) (hc : B.Admits ⟨n,c⟩) (ho : IsOpen U)
    (hz : z ∈ chartPart c U) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u U →
    ∃ b : Fin n → H n, Tendsto (fun r => ((n-2).factorial : ℝ) *
      Trace.wedgeCoefficient (sample (u ∘ c.symm) z b r)) (𝓝[>] 0)
        (𝓝 (squareRatio a u (c.symm z))) := by
  let := h.charted
  intro hu
  have hf := smooth_in_chart h hc ho (hu.of_le (by simp)) z hz
  have hm : SmoothAt (H n) u (c.symm z) :=
    Coordinates.smooth_pull (hu.contMDiffAt (ho.mem_nhds hz.2))
  have ha := a.in_frame hc hz.1
  refine ⟨eigenAxes ha hf,?_⟩
  rw [squareRatio,← chart_ratio a hc hz.1 hm]
  exact square_by_means hn ha hf

end DivisorNeighborhoods.Lecture
