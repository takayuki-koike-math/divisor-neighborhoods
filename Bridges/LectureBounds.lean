module

public import Bridges.ScaledMetric
public import Bridges.LectureKahler
public import Bridges.LectureLevi

/-!
# Equation (4.5) in ANNS coordinates

Both inequalities use the ANNS real unit ball (g = 2 Re h).
For the two-form the bound holds on every pair of unit vectors.
The chart centered at x is used for both operators.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Coefficients Filter Set
open scoped Topology ContDiff Manifold ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    {A : ComplexGeometry.Atlas X} {h : A.Pure n} (a : Fundamental.Metric h)
    {Y : Set X} {ψ r : X → ℝ} {x : X} {μ : ℕ}

/-- The last two bounds of (4.5) taken on the real unit ball. -/
def boundsAt (ψ : X → ℝ) (x : X) (C D : ℝ) : Prop :=
  let u := ψ ∘ (h.coord x).symm
  let z := h.coord x x
  let unit := fun v => OneOne.g (a.val x) v v ≤ 1
  (∀ v, unit v → |fderiv ℝ u z v| ^ 2 ≤ C) ∧
    (∀ v w, unit v → unit w → |Cartesian.ddc u z v w| ≤ D)

def estimates (Y : Set X) (ψ r : X → ℝ) (μ : ℕ) : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ x in punctured Y,
    c * r x ^ 2 ≤ Real.exp (-ψ x) ∧ Real.exp (-ψ x) ≤ B * r x ^ 2 ∧
    boundsAt a ψ x (B * (r x ^ 2)⁻¹) (B * r x ^ (2 * μ))

theorem unit_ball (x : X) (v : H n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      ((Ω.toBackground.length x).size x v ≤ 1 ↔ OneOne.g (a.val x) v v ≤ 1) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  have hx := (h.coord x).map_source (h.mem x)
  change Real.sqrt (thetaEntry (ANNS.ManifoldExteriorDerivative.coordinate (h.coord x)
    Ω.sectionForm (h.coord x x)) v) ≤ 1 ↔ _
  rw [Real.sqrt_le_one,he,coordinate_section a (h.admitted x) hx,
    fundamental_length (a.in_frame (h.admitted x) hx).isHermitian,h.matrix_self]

theorem boundsAt_iff (C D : ℝ) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form → SmoothAt (H n) ψ x →
      (boundsAt a ψ x C D ↔ operatorBounds Ω.toBackground ψ x x C D) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hs
  have hball := fun v => unit_ball a x v Ω he
  have hd (v w : H n) : ‖levi (H n) ψ x ![v,w]‖ =
      |Cartesian.ddc (ψ ∘ (h.coord x).symm) (h.coord x x) v w| := by
    rw [levi,ddc_agrees hs.two,Complex.norm_real,Real.norm_eq_abs]
    rfl
  constructor
  · rintro ⟨hg,ht⟩
    constructor
    · intro v hv
      rw [Real.norm_eq_abs]
      exact hg v ((hball v).mp hv)
    · intro v hv
      have hv' : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
      change ‖levi (H n) ψ x v‖ ≤ D
      rw [hv',hd]
      exact ht _ _ ((hball _).mp (hv 0)) ((hball _).mp (hv 1))
  · rintro ⟨hg,ht⟩
    constructor
    · intro v hv
      have hv' := hg v ((hball _).mpr hv)
      rw [Real.norm_eq_abs] at hv'
      exact hv'
    · intro v w hv hw
      rw [← hd]
      refine ht ![v,w] ?_
      intro i
      fin_cases i
      · exact (hball _).mpr hv
      · exact (hball _).mpr hw

theorem estimates_iff :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      (∀ x ∉ Y, SmoothAt (H n) ψ x) →
      (estimates a Y ψ r μ ↔ Estimates45 Ω.toBackground Y ψ r μ) := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hs
  have hn := eventually_punctured isOpen_univ (subset_univ Y)
  constructor
  · rintro ⟨c,B,hc,hB,hb⟩
    refine ⟨c,B,hc,hB,?_⟩
    filter_upwards [hn,hb] with x hx ⟨hl,hu,hg⟩
    exact ⟨hl,hu,(boundsAt_iff a _ _ Ω he (hs x hx.2)).mp hg⟩
  · rintro ⟨c,B,hc,hB,hb⟩
    refine ⟨c,B,hc,hB,?_⟩
    filter_upwards [hn,hb] with x hx ⟨hl,hu,hg⟩
    exact ⟨hl,hu,(boundsAt_iff a _ _ Ω he (hs x hx.2)).mpr hg⟩

end DivisorNeighborhoods.Lecture
