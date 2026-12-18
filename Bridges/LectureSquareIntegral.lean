module

public import Bridges.LectureIntegration
public import Bridges.FluxIntegral

/-!
# Coordinate formula for the measure integrated in Lemma 4.2

No positivity or vanishing theorem for the potential is used here.
The ordinary real integral, the positive part (possibly infinite)
and the integrability test are all invariant under this conversion.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ManifoldExteriorDerivative Atlas.Pure
open Exterior Kahler Filter Set Complex
open scoped ContDiff Manifold ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory PositiveDensity
open scoped ENNReal

variable {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Nonempty P]
    {p : P → X} (hp : Topology.IsOpenEmbedding p) {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {c : OpenPartialHomeomorph X (H n)}
    [MeasurableSpace P] {ν : Measure P} {s : Set P}

variable {u : X → ℝ} {z : H n}

/-- The coefficient relative to ordinary real coordinate volume. -/
def chartBulk (u : X → ℝ) (c : OpenPartialHomeomorph X (H n)) (z : H n) : ℝ :=
  ((2:ℂ)^n * Bidegree.density n (chartSquare a u c z)).re

theorem relative_to_absolute (hn : 2 ≤ n) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      volumeDensity a c z * (squareRatio a u (c.symm z) : ℂ) =
        2^n * Bidegree.density n (chartSquare a u c z) := by
  let := h.charted
  intro hu
  let x := c.symm z
  have he : Bidegree.density n (square a u x) / (a.val x).det =
      (squareRatio a u x : ℂ) := by
    have hd : Bidegree.density n (square a u x) =
        ((n-2).factorial : ℂ) * (Trace.wedgeCoefficient (eigen (a.property.1 x) hu.two) : ℂ) *
        (a.val x).det := square_density hn (a.property.1 x) hu.two
    rw [squareRatio,hd,mul_div_cancel_right₀ _ (a.property.1 x).det_pos.ne']
    simp
  have hq := (chart_ratio a hc hz hu).trans he
  rw [volumeDensity,← hq,mul_assoc,mul_div_cancel₀ _ (a.in_frame hc hz).det_pos.ne']

theorem chart_bulk_eq (hn : 2 ≤ n) (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    letI := h.charted
    SmoothAt (H n) u (c.symm z) →
      (volumeDensity a c z).re * squareRatio a u (c.symm z) = chartBulk a u c z := by
  let := h.charted
  intro hu
  rw [chartBulk,← relative_to_absolute a hn hc hz hu,Complex.mul_re,
    ofReal_re,ofReal_im,mul_zero,sub_zero]

variable [T2Space X] [SigmaCompactSpace X] [BorelSpace P]

omit [Nonempty P] in
include hp in
theorem continuous_ratio (hn : 2 ≤ n) (hv : IsVolume a p ν) :
    letI := h.charted
    Regular (H n) p u → Continuous (squareRatio a u ∘ p) := by
  let := h.charted
  let := h.complex ∞
  intro hu
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  have : SecondCountableTopology P := hp.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : LocallyCompactSpace P := hp.locallyCompactSpace
  have : SigmaCompactSpace P := inferInstance
  have : T2Space P := hp.isEmbedding.t2Space
  obtain ⟨Ω,he,hv⟩ := hv
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  exact (hv.continuous_coefficient hp.continuous hn' hu).congr fun x =>
    (square_ratio a hn Ω he (hu x)).symm

include hp in
theorem integral_in_chart (ha : a.Kahler) (hn : 2 ≤ n) {K : Set X}
    (hK : IsCompact K) (hi : ∀ x, p x ∈ K) (hv : VolumeLaw (p := p) a ν)
    (hc : A.Admits ⟨n,c⟩) (hs : MeasurableSet s) (hsub : ∀ x ∈ s, p x ∈ c.source) :
    letI := h.charted
    Regular (H n) p u →
      ((∫⁻ x in s, ENNReal.ofReal (squareRatio a u (p x)) ∂ν) =
        (∫⁻ z in (c ∘ p) '' s, ENNReal.ofReal (chartBulk a u c z)) ∧
       (IntegrableOn (squareRatio a u ∘ p) s ν ↔ IntegrableOn (chartBulk a u c) ((c ∘ p) '' s)) ∧
       (∫ x in s, squareRatio a u (p x) ∂ν) =
        ∫ z in (c ∘ p) '' s, chartBulk a u c z) := by
  let := h.charted
  intro hu
  have hv' := (volume_iff_law hp a ha (by omega) hK hi).mpr hv
  have hf := continuous_ratio hp a hn hv' hu
  apply integrate_in_chart hp a hv hc hs hsub hf.measurable
  intro x hx
  have ht : SmoothAt (H n) u (c.symm (c (p x))) := by
    rw [c.left_inv (hsub _ hx)]
    exact hu x
  have he := chart_bulk_eq a hn hc (c.map_source (hsub _ hx)) ht
  rw [c.left_inv (hsub _ hx)] at he
  exact he

end DivisorNeighborhoods.Lecture
