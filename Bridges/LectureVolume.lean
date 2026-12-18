module

public import Bridges.LectureKahler
public import Bridges.LectureWedge
public import Bridges.KahlerVolume

/-!
# The scalar density integrated in Lemma 4.2

Use the exterior product and the top coefficient in ANNS III directly.
The density relative to the ANNS complex volume is det(A) times the
one relative to the Kähler volume. For the real coordinate volume this
factor becomes 2ⁿ det(A). Both comparisons hold pointwise before integration.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry Bidegree
open Exterior Kahler OneOne
open scoped Manifold ContDiff ComplexOrder TangentNorm
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    {A : ComplexGeometry.Atlas X} {h : A.Pure n} (a : Fundamental.Metric h)
    {u : X → ℝ} {x : X}

theorem dimension (n : ℕ) : Module.finrank ℂ (H n) = n := by
  change Module.finrank ℂ (Fin n → ℂ) = n
  rw [Module.finrank_pi,Fintype.card_fin]

def ddcu (n : ℕ) [ChartedSpace (H n) X] (u : X → ℝ) (x : X) : Alg n :=
  complexLevi (localFn (H n) u x) (chartAt (H n) x x)

def square (u : X → ℝ) (x : X) : Alg n :=
  letI := h.charted
  ddcu n u x ^ 2 * a.form.val x ^ (n-2)

def squareRatio (u : X → ℝ) (x : X) : ℝ :=
  ((density n (square a u x)) / (a.val x).det).re

theorem realize_at (x : X) :
    letI := h.charted
    pull (chartDifferential (H n) x) (realize n (a.form.val x)) =
      put (toSection a.form x) := by
  let := h.charted
  let := h.complex ∞
  change pull (chartDifferential (H n) x) (realize n (ppForm singleRow (a.val x))) = _
  rw [realize_agrees,pull_put,chartDifferential_eq]
  rfl

theorem realize_at_volume (x : X) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      pull (chartDifferential (H n) x) (realize n (riemannianVolume (a.val x))) =
        Ω.volumeAt x := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  rw [remark_1_25_volume (a.property.1 x),map_smul,map_pow,map_smul,map_pow,
    Form.volumeAt,dimension,divided,he]
  exact congrArg (fun v => (n.factorial : ℂ)⁻¹ • v ^ n) (realize_at a x)

theorem realize_at_square (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      SmoothAt (H n) u x →
      pull (chartDifferential (H n) x) (realize n (square a u x)) =
        (Ω.squareCoefficient u x : ℂ) • Ω.volumeAt x := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  rw [← Ω.square_eq hn' hu,dimension,square,ddcu,map_mul,map_pow,map_pow,realize_ddc hu.two,
    map_mul,map_pow,map_pow,realize_at,pull_put,he,sq]
  exact mul_assoc (put (leviForm (H n) u x)) (put (leviForm (H n) u x)) _

/-- Compute the integrated coefficient using only lecture notation on
the left. It is independent of the smooth-form representative Ω. -/
theorem square_coefficient (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      SmoothAt (H n) u x →
      square a u x = (Ω.squareCoefficient u x : ℂ) • riemannianVolume (a.val x) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu
  let c := ((n-2).factorial : ℂ) * (Trace.wedgeCoefficient (eigen (a.property.1 x) hu.two) : ℂ)
  have hs : square a u x = c • riemannianVolume (a.val x) :=
    square_identity hn (a.property.1 x) hu.two
  have ht := realize_at_square a hn Ω he hu
  rw [hs,map_smul,map_smul,realize_at_volume a x Ω he] at ht
  have hz : (c - (Ω.squareCoefficient u x : ℂ)) • Ω.volumeAt x = 0 := by
    exact (sub_smul c (Ω.squareCoefficient u x : ℂ) (Ω.volumeAt x)).trans (sub_eq_zero.mpr ht)
  rw [hs,sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (Ω.volumeAt_ne_zero x))]

theorem square_real_volume (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form → SmoothAt (H n) u x →
      square a u x = ((Ω.squareCoefficient u x : ℂ) * (a.val x).det * 2 ^ n) •
        orientedVolume n := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu
  rw [square_coefficient a hn Ω he hu,riemannianVolume_eq (a.property.1 x),
    volume_real,smul_smul,smul_smul]

theorem square_relative (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form → SmoothAt (H n) u x →
      density n (square a u x) / (a.val x).det = (Ω.squareCoefficient u x : ℂ) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu
  have ha := a.property.1 x
  rw [density_eq ha (square_coefficient a hn Ω he hu),mul_div_cancel_right₀ _ ha.det_pos.ne']

theorem square_ratio (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      SmoothAt (H n) u x → squareRatio a u x = Ω.squareCoefficient u x := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu
  rw [squareRatio,square_relative a hn Ω he hu,Complex.ofReal_re]

theorem square_zero_at (hn : 2 ≤ n) :
    letI := h.charted
    SmoothAt (H n) u x → (complexHessian n u x).PosSemidef →
      (square a u x = 0 ↔ (complexHessian n u x).rank ≤ 1) := by
  let := h.charted
  intro hu hp
  exact square_zero_iff hn (a.property.1 x) hu.two hp

theorem same_background :
    letI := h.charted
    letI := h.complex ∞
    ∀ Θ Ω : Kahler.Form (H n) X, Θ.sectionForm = toSection a.form →
      Ω.sectionForm = toSection a.form → Θ.toBackground = Ω.toBackground := by
  let := h.charted
  let := h.complex ∞
  intro Θ Ω hΘ he
  have aux {k l : Background (H n) X} (e : k.coeff = l.coeff) : k = l := by
    cases k
    cases l
    cases e
    rfl
  apply aux
  change (fun z => Θ.localForm z ∘ chartAt (H n) z) =
    (fun z => Ω.localForm z ∘ chartAt (H n) z)
  unfold Form.localForm
  rw [hΘ,he]

section
open MeasureTheory
variable {P : Type} [TopologicalSpace P] [MeasurableSpace P]
    {p : P → X} {ν : Measure P}

/-- Take the volume of the prescribed section, independent of the set
of adapted centers used to construct an ANNS smooth representative. -/
def IsVolume (p : P → X) (ν : Measure P) : Prop :=
  letI := h.charted
  letI := h.complex ∞
  ∃ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form ∧ Ω.IsVolume p ν

theorem volume_iff :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      (IsVolume a p ν ↔ Ω.IsVolume p ν) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  refine ⟨?_,fun hv => ⟨Ω,he,hv⟩⟩
  rintro ⟨Θ,hΘ,hv⟩
  have hb := same_background a Θ Ω hΘ he
  unfold Form.IsVolume at hv ⊢
  rwa [hb] at hv

end

end DivisorNeighborhoods.Lecture
