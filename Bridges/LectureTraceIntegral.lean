module

public import Bridges.LectureLeviTrace

/-!
# The matrix formula in any admitted chart, including the volume density

Compare with the intrinsic integrand of Lemma 4.2. In particular, the
two factorials in divided powers and the factor 2ⁿ in real volume never
enter the same normalization.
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

open ComplexGeometry MeasureTheory Set Atlas.Pure
open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {c : OpenPartialHomeomorph X (H n)}
    {u : X → ℝ} {z : H n}

theorem levi_square_chart (hn : 2 ≤ n) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      leviSquare (h.matrixIn a.val c z) (u ∘ c.symm) z =
        (squareRatio a u (c.symm z) : ℂ) := by
  let := h.charted
  intro hu
  have e := chart_ratio a hc hz hu
  rw [chartSquare, levi_square_density hn (a.in_frame hc hz)] at e
  rw [e, squareRatio]
  have he : density n (square a u (c.symm z)) =
      ((n-2).factorial : ℂ) * (Trace.wedgeCoefficient (eigen (a.property.1 _) hu.two) : ℂ) *
        (a.val (c.symm z)).det := square_density hn (a.property.1 _) hu.two
  rw [he, mul_div_cancel_right₀ _ (a.property.1 _).det_pos.ne']
  simp

theorem levi_square_intrinsic (hn : 2 ≤ n) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      SmoothAt (H n) u (c.symm z) →
      leviSquare (h.matrixIn a.val c z) (u ∘ c.symm) z =
        (Ω.squareCoefficient u (c.symm z) : ℂ) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu
  rw [levi_square_chart a hn hc hz hu, square_ratio a hn Ω he hu]

/-- A formula using just the matrix of the metric and mixed derivatives
in the chart. The factor 2ⁿ converts ANNS volume into real volume. -/
def realMatrixDensity (u : X → ℝ) (c : OpenPartialHomeomorph X (H n)) (z : H n) : ℝ :=
  let G := h.matrixIn a.val c z
  ((2 : ℂ) ^ n * G.det * leviSquare G (u ∘ c.symm) z).re

theorem matrix_density (hn : 2 ≤ n) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    chartBulk a u c z = realMatrixDensity a u c z := by
  rw [chartBulk, chartSquare, density_eq (a.in_frame hc hz)
    (levi_square hn (a.in_frame hc hz) (u ∘ c.symm) z), realMatrixDensity]
  rw [mul_comm (leviSquare _ _ _), ← mul_assoc]

variable {P : Type} [TopologicalSpace P] [Nonempty P] [MeasurableSpace P]
    {p : P → X} (hp : Topology.IsOpenEmbedding p) {ν : Measure P} {s : Set P}
    [T2Space X] [SigmaCompactSpace X] [BorelSpace P]

include hp in
theorem integral_matrix (ha : a.Kahler) (hn : 2 ≤ n) {K : Set X}
    (hK : IsCompact K) (hi : ∀ x, p x ∈ K) (hv : VolumeLaw (p := p) a ν)
    (hc : A.Admits ⟨n,c⟩) (hs : MeasurableSet s) (hsub : ∀ x ∈ s, p x ∈ c.source) :
    letI := h.charted
    Regular (H n) p u →
      ((∫⁻ x in s, ENNReal.ofReal (squareRatio a u (p x)) ∂ν) =
        (∫⁻ z in (c ∘ p) '' s, ENNReal.ofReal (realMatrixDensity a u c z)) ∧
       (IntegrableOn (squareRatio a u ∘ p) s ν ↔
          IntegrableOn (realMatrixDensity a u c) ((c ∘ p) '' s)) ∧
       (∫ x in s, squareRatio a u (p x) ∂ν) =
         ∫ z in (c ∘ p) '' s, realMatrixDensity a u c z) := by
  let := h.charted
  intro hu
  have h₁ : Set.EqOn (chartBulk a u c) (realMatrixDensity a u c) ((c ∘ p) '' s) := by
    rintro _ ⟨x,hx,rfl⟩
    exact matrix_density a hn hc (c.map_source (hsub x hx))
  have hm : MeasurableSet ((c ∘ p) '' s) :=
    image_borel hp hs hsub
  obtain ⟨hl,hi',hb⟩ := integral_in_chart hp a ha hn hK hi hv hc hs hsub hu
  have he := (ae_restrict_mem (μ := volume) hm).mono h₁
  refine ⟨hl.trans (lintegral_congr_ae (he.mono fun _ h' => congrArg ENNReal.ofReal h')),
    hi'.trans (integrableOn_congr_fun h₁ hm), hb.trans (setIntegral_congr_fun hm h₁)⟩

end DivisorNeighborhoods.Lecture
