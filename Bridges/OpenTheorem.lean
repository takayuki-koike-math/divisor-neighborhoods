module

public import Bridges.OpenCriterion

/-!
# Theorem 1.3(1) with a Kähler neighborhood of Y

The divisor, the flat extension and the generating section are defined
using the original space. The metric on an open submanifold and the
choice of reference norm are independent of these data. In particular
the upper bound works simultaneously for all choices of flat extension.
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
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


theorem theorem_1_3_1_near_Pic (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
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
  exact ⟨order_positive_explicit (WeilOrder.positive hd hY hne) β,
    local_obstruction h hd hne hk hY hU hu hs hp ht hb hg hfreq _ (exponent_gt β).le⟩

private theorem first_missing {P : ℕ → Prop} {K : ℕ} (h₀ : P 0)
    (hmono : ∀ {j k}, j ≤ k → P k → P j) (hK : ¬ P K) :
    ∃! l : ℕ, 1 ≤ l ∧ l ≤ K ∧ ∀ k, P k ↔ k < l := by
  classical
  have he : ∃ k, ¬ P k := ⟨K,hK⟩
  have ha : ∀ k, P k ↔ k < Nat.find he := fun k =>
    ⟨fun e => lt_of_not_ge fun hle => Nat.find_spec he (hmono hle e),
      fun hlt => of_not_not (Nat.find_min he hlt)⟩
  refine ⟨Nat.find he,⟨(ha 0).mp h₀,Nat.find_min' he hK,ha⟩,?_⟩
  rintro j ⟨_,_,hj⟩
  exact le_antisymm (le_of_not_gt fun hlt => Nat.find_spec he ((hj _).mpr hlt))
    (le_of_not_gt fun hlt => (lt_irrefl j) ((hj j).mp ((ha _).mpr hlt)))

/-- Restrict a global section of the comparison module to Y. -/
abbrev restrictComparison {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : supportOf A D ⊆ ⋃ i, V i) (b : Ueda.Flat.Cocycle V) (k : ℕ)
    (s : Line.H0 (Line.comparisonModule h hd ho hc b k)) :
    Line.H0 (Line.comparisonModule h hd ho hc b 0) :=
  Line.Frames.down (hy := supportAnalytic A D) (hc := (Line.divisorCommon h hd ho hc b).covers)
    (Nat.zero_le k) s

/-- The cutoff for a fixed generator is expressed by restrictions of
generating sections, without using a compatible system of lifts. -/
theorem first_missing_section {K : ℕ}
    (hf : ¬ FlatNear h (supportAnalytic A D) K (onDivisor h hd K))
    {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : supportOf A D ⊆ ⋃ i, V i)
    (b : Ueda.Flat.Cocycle V)
    (z : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hz : Line.Generates z) :
    let P := Line.comparisonModule h hd ho hc b
    ∃! l : ℕ, 1 ≤ l ∧ l ≤ K ∧ ∀ k,
      (∃ s : Line.H0 (P k), Line.Generates s ∧ restrictComparison h hd ho hc b k s = z) ↔ k < l := by
  let := h.charted
  let := h.complex ∞
  intro P
  let F := WeilFrames.choose A hd
  let L := F.frames.bundle h
  let p := Line.divisorCommon h hd ho hc b
  let C := Flat.comparison L p Prod.snd (fun _ _ hi => hi.2)
  have hp := Line.firstFailure_pos (h := h) (hy := supportAnalytic A D)
    (L := C) (hc := p.covers) hz
  have he := Line.lifts_below (h := h) (hy := supportAnalytic A D)
    (L := C) (hc := p.covers) hz
  have eq (k : ℕ) : Line.extendsTo h hd ho hc b z k ↔
      ∃ s : Line.H0 (P k), Line.Generates s ∧ restrictComparison h hd ho hc b k s = z :=
    Line.generating_lift (hy := supportAnalytic A D) (hF := p.covers) h hz k
  simp_rw [← eq]
  apply first_missing (P := Line.extendsTo h hd ho hc b z)
  · exact (he 0).mpr (by simpa using hp)
  · intro j k a e
    exact (he j).mpr (lt_of_le_of_lt (Nat.cast_le.mpr a) ((he k).mp e))
  · exact fun e => hf ⟨I,V,ho,hc,b,(Line.flat_iff_center h hd ho hc b K).mpr ⟨z,hz,e⟩⟩

/-- Theorem 1.3(1) before shrinking X. All the geometric input is local
to Y. A failure occurs at a positive order bounded by the displayed K. -/
theorem theorem_1_3_1_near (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let K := Ideals.orderFor (mMax D hY) (exponent β)
    ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V),
      let P := Line.comparisonModule h hd ho hc b
      ∀ τ₀ : Line.H0 (P 0), Line.Generates τ₀ →
        ∃! l : ℕ, 1 ≤ l ∧ l ≤ K ∧ ∀ k,
          (∃ τ : Line.H0 (P k), Line.Generates τ ∧ restrictComparison h hd ho hc b k τ = τ₀) ↔
            k < l := by
  let := h.charted
  intro Y hs hp ht hb hg hr K I V ho hc b P τ₀ hτ
  have hf := (theorem_1_3_1_near_Pic h hd hne hk hY hU hu hs hp ht hb hg hr).2 K le_rfl
  exact first_missing_section h hd hf ho hc b τ₀ hτ

/-- With the reference metric and inequality in exactly the form of §4.
The failure at K rules out infinite type for the specified section. -/
theorem finite_type_near (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β →
    let F := WeilFrames.choose A hd
    ∀ H₀ : Reference (F.frames.bundle h),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in punctured Y,
        Φ x ≤ C * H₀.radius F.cover (F.frames.equations h) x ^ (-β)) →
      (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
      ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
        (b : Ueda.Flat.Cocycle V),
        let P := Line.comparisonModule h hd ho hc b
        ∀ τ₀ : Line.H0 (P 0), Line.Generates τ₀ →
          ∃ m : ℕ, 1 ≤ m ∧
            ¬ ∃ τ : Line.H0 (P m), Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = τ₀ := by
  let := h.charted
  intro Y hs hp ht hb F H₀ hg hr I V ho hc b P τ₀ hτ
  obtain ⟨l,⟨hl,_,he⟩,_⟩ := theorem_1_3_1_near h hd hne hk hY hU hu hs hp ht hb
    ((F.power_iff h hY H₀).mpr hg) hr ho hc b τ₀ hτ
  exact ⟨l,hl,fun e => (lt_irrefl l) ((he l).mp e)⟩

/-- A separate first failure when the flat bundle is allowed to vary. -/
theorem first_nonflat_near (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    FlatOnSupport h hd →
    ∃! l : ℕ, 1 ≤ l ∧ l ≤ Ideals.orderFor (mMax D hY) (exponent β) ∧
      ∀ k, FlatNear h (supportAnalytic A D) k (onDivisor h hd k) ↔ k < l := by
  let := h.charted
  intro Y hs hp ht hb hg hr h0
  exact first_missing ((Line.flatNear_zero h hd hY).mpr h0) (Line.flatNear_mono h hd)
    ((theorem_1_3_1_near_Pic h hd hne hk hY hU hu hs hp ht hb hg hr).2 _ le_rfl)

end DivisorNeighborhoods.VersionSeven
