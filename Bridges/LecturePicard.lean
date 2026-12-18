module

public import Bridges.LectureSheaf
public import Bridges.LineClass

/-!
# A uniform obstruction in the Picard group

No ambient unitary flat bundle represents the class of the divisor
line on the indicated infinitesimal neighborhoods. The statement
does not ask for trivializations, choices of extensions or generators.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n) (w : Fundamental.PositiveForm h)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}
/-- Uniform finite-order obstruction. A point of rank ≥ 2 arbitrarily near
the support suffices. The order is chosen before the flat data. -/
theorem obstruction_Pic (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, 2 ≤ (complexHessian n Φ x).rank) →
    0 < mMax D hY ∧ ∀ μ : ℕ, β + 1 < (μ : ℝ) →
      ∀ k ≥ Ideals.orderFor (mMax D hY) μ,
        ¬ FlatNear h (supportAnalytic A D) k (onDivisor h hd k) := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb hg hr
  obtain ⟨hm,hfail⟩ := first_obstruction_sheaf h w hd hw hY hU hu hs hp ht hb hg hr
  refine ⟨hm,?_⟩
  intro μ hμ k hk he
  obtain ⟨I,V,ho,hc,b,z,hz⟩ := (Line.flatNear_iff h hd k).mp he
  let p := Line.divisorCommon h hd ho hc b
  exact (hfail μ hμ (I × X) p Prod.snd (fun _ _ hi => hi.2) k hk).1 z hz

/-- The least integer strictly larger than β + 1 for β ≥ 0. -/
def exponent (β : ℝ) := ⌊β⌋₊ + 2

theorem exponent_gt (β : ℝ) : β + 1 < (exponent β : ℝ) := by
  have ht := Nat.lt_floor_add_one β
  unfold exponent
  push_cast
  linarith

theorem exponent_min {β : ℝ} (hb : 0 < β) {μ : ℕ} (hμ : β + 1 < (μ : ℝ)) :
    exponent β ≤ μ := by
  have he : ((⌊β⌋₊ + 1 : ℕ) : ℝ) < (μ : ℝ) := by
    push_cast
    linarith [Nat.floor_le hb.le]
  exact Nat.succ_le_of_lt (Nat.cast_lt.mp he)

theorem order_positive_explicit {m : ℕ} (hm : 0 < m) (β : ℝ) :
    1 ≤ Ideals.orderFor m (exponent β) := by
  have he := Nat.le_mul_of_pos_left (2 * exponent β + 1) hm
  unfold Ideals.orderFor
  unfold exponent at *
  omega

/-- Theorem 1.3(1) for an effective nonzero Weil divisor. The order works
for all flat extensions and all choices of the fixed generator. -/
theorem theorem_1_3_1_Pic (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let K := Ideals.orderFor (mMax D hY) (exponent β)
    1 ≤ K ∧ ∀ k ≥ K, ¬ FlatNear h (supportAnalytic A D) k (onDivisor h hd k) := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb hg hr K
  let F := WeilFrames.choose A hd
  have : (punctured Y).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) ho Subset.rfl
    exact hz' hz
  have hfreq := (eventually_punctured hU hu).frequently.mono hr
  obtain ⟨hm,hfail⟩ := obstruction_Pic h w hd hw hY hU hu hs hp ht hb hg hfreq
  exact ⟨order_positive_explicit hm β,hfail (exponent β) (exponent_gt β)⟩

/-- v7 with the prescribed global section of the comparison module.
The flat extension may be given on an arbitrary open cover near Y. -/
theorem theorem_1_3_1_comparison (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let K := Ideals.orderFor (mMax D hY) (exponent β)
    1 ≤ K ∧ ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V)
      (z : Line.H0 (Line.comparisonModule h hd ho hc b 0)), Line.Generates z →
        (∀ k ≥ K, ¬ Line.extendsTo h hd ho hc b z k) ∧
        ¬ (∀ k, Line.extendsTo h hd ho hc b z k) := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb hg hr K
  obtain ⟨hk,hf⟩ := theorem_1_3_1_Pic h w hd hw hne hY hU hu hs hp ht hb hg hr
  refine ⟨hk,?_⟩
  intro I V ho hc b z hz
  have he (k : ℕ) (ha : K ≤ k) (e : Line.extendsTo h hd ho hc b z k) : False :=
    hf k ha ⟨I,V,ho,hc,b,(Line.flat_iff_center h hd ho hc b k).mpr ⟨z,hz,e⟩⟩
  exact ⟨he,fun hi => he K le_rfl (hi K)⟩

/-- If the divisor line is unitary flat on the support, there is a
first strictly positive order where no unitary flat bundle works.
Both sides of the cutoff quantify over *all* flat structures. -/
theorem first_nonflat (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    FlatOnSupport h hd →
    ∃! l : ℕ, 0 < l ∧ l ≤ Ideals.orderFor (mMax D hY) (exponent β) ∧
      ∀ k, FlatNear h (supportAnalytic A D) k (onDivisor h hd k) ↔ k < l := by
  let := h.charted
  let := h.complex ∞
  intro Y hs hp ht hb hg hr h0
  classical
  let P := fun k => FlatNear h (supportAnalytic A D) k (onDivisor h hd k)
  have hz : P 0 := (Line.flatNear_zero h hd hY).mpr h0
  let K := Ideals.orderFor (mMax D hY) (exponent β)
  have hn : ¬ P K := (theorem_1_3_1_Pic h w hd hw hne hY hU hu hs hp ht hb hg hr).2 _ le_rfl
  have he : ∃ k, ¬ P k := ⟨K,hn⟩
  have ha : ∀ k, P k ↔ k < Nat.find he := by
    intro k
    exact ⟨fun e => lt_of_not_ge fun hle =>
      Nat.find_spec he (Line.flatNear_mono h hd hle e),
      fun hlt => of_not_not (Nat.find_min he hlt)⟩
  refine ⟨Nat.find he,⟨(ha 0).mp hz,Nat.find_min' he hn,ha⟩,?_⟩
  rintro j ⟨_,_,hj⟩
  exact le_antisymm (le_of_not_gt fun hlt => (Nat.find_spec he) ((hj _).mpr hlt))
    (le_of_not_gt fun hlt => (lt_irrefl j) ((hj j).mp ((ha _).mpr hlt)))

end DivisorNeighborhoods.VersionSeven
