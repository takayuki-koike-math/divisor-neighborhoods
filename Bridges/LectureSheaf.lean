module

public import Bridges.LectureWeil
public import Bridges.LineDivisor
public import Bridges.LineComparison

/-!
# Theorem 1.3(1) in terms of global sections of invertible modules

The neighborhood is the closed space with structure sheaf O_X / I_Y^(k+1).
The section at order zero is fixed. No compatibility between the lifts
at positive orders is required. The bound works for all choices of flat
structure and comparison charts.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n) (w : Fundamental.PositiveForm h)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}
    {I : Type} {Z : I → Set X}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : supportOf A D → X) ⁻¹' Z i)}

/-- Lemma 4.1 with v7's multiplicity and a single lift, for any reference
metric and any identification. Here the line bundle and the equations
are obtained directly from the given effective divisor. -/
theorem lemma_4_1_sheaf (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ} (hμ : 0 < μ) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := WeilFrames.choose A hd
    let L := F.frames.bundle h
    let G := F.frames.equations h
    ∀ (H₀ : Reference L) {R : Type} (p : Flat.NeighborhoodCocycleExtension Y Z t R)
      (j : R → X) (hj : ∀ i, p.domain i ⊆ F.frames.W (j i)),
      let P := Line.onY h (supportAnalytic A D) (Flat.comparison L p j hj) p.covers
      ∀ z : Line.H0 (P 0), Line.Generates z →
      Line.Lifts z (Ideals.orderFor (mMax D hY) μ) → ∃ Hμ : Reference L,
        estimates w.metric Y (Hμ.weight F.cover G) (H₀.radius F.cover G) μ := by
  let := h.charted
  let := h.complex ∞
  intro _ _ _ _ H₀ R p j hj P z hz he
  obtain ⟨τ,ht⟩ := Line.center_exists z hz
  obtain ⟨e⟩ := (Line.lifts_iff hz _ τ ht).mp he
  exact lemma_4_1_Weil h w hd (t := t) hw hne hY hμ H₀ p j hj τ e

/-- Uniform finite-order obstruction. A point of rank ≥ 2 arbitrarily near
the support suffices. The order is chosen before the flat data. -/
theorem first_obstruction_sheaf (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := (WeilFrames.choose A hd).frames
    let L := F.bundle h
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, 2 ≤ (complexHessian n Φ x).rank) →
    0 < mMax D hY ∧ ∀ μ : ℕ, β + 1 < (μ : ℝ) →
      ∀ {K : Type} {V : K → Set X}
        {c : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' V i)}
        (R : Type) (p : Flat.NeighborhoodCocycleExtension Y V c R)
        (j : R → X) (hj : ∀ i, p.domain i ⊆ F.W (j i)),
        let P := Line.onY h (supportAnalytic A D) (Flat.comparison L p j hj) p.covers
        ∀ k ≥ Ideals.orderFor (mMax D hY) μ,
          (∀ s : Line.H0 (P k), ¬ Line.Generates s) ∧
          IsEmpty (Line.Structure _ ≅ P k) ∧
          ∀ z : Line.H0 (P 0), Line.Generates z →
            ¬ Line.Lifts z k ∧ ¬ Line.InfiniteType z ∧
              0 < Line.firstFailure z ∧ Line.firstFailure z ≤ (k : ℝ≥0∞) := by
  let := h.charted
  let := h.complex ∞
  intro Y F L hs hp ht hb hg hr
  obtain ⟨hm,hfail⟩ := first_obstruction_Weil h w hd hw hY hU hu hs hp ht hb hg hr
  refine ⟨hm,?_⟩
  intro μ hμ K V c R p j hj P k hk
  exact Line.no_generator h (supportAnalytic A D) p.covers k _ fun τ =>
    (hfail μ hμ R p j hj τ).2.2.1 k hk

/-- Theorem 1.3(1) for an effective nonzero Weil divisor. The order works
for all flat extensions and all choices of the fixed generator. -/
theorem theorem_1_3_1_sheaf (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := (WeilFrames.choose A hd).frames
    let L := F.bundle h
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {K : Type} {V : K → Set X}
      {c : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' V i)}
      (R : Type) (p : Flat.NeighborhoodCocycleExtension Y V c R)
      (j : R → X) (hj : ∀ i, p.domain i ⊆ F.W (j i)),
      let P := Line.onY h (supportAnalytic A D) (Flat.comparison L p j hj) p.covers
      IsEmpty (Line.Structure _ ≅ P k) ∧
        ∀ z : Line.H0 (P 0), Line.Generates z →
          (¬ ∃ s : Line.H0 (P k), Line.Generates s ∧ Line.Frames.down (Nat.zero_le k) s = z) ∧
          ¬ Line.InfiniteType z ∧ 0 < Line.firstFailure z ∧ Line.firstFailure z ≤ (k : ℝ≥0∞) := by
  let := h.charted
  let := h.complex ∞
  intro _ _ _ hs hp ht hb hg hr
  let F := WeilFrames.choose A hd
  have : (punctured (supportOf A D)).NeBot := punctured_nontrivial.mpr fun ho => by
    obtain ⟨z,hz,hz'⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) ho Subset.rfl
    exact hz' hz
  have hfreq := (eventually_punctured hU hu).frequently.mono hr
  let m := mMax D hY
  obtain ⟨hm,hfail⟩ := first_obstruction_sheaf h w hd hw hY hU hu hs hp ht hb hg hfreq
  obtain ⟨μ,hμ,hpos⟩ := choose_order hm hb
  refine ⟨Ideals.orderFor m μ,hpos,?_⟩
  intro K V c R p j hj P
  obtain ⟨hn,he,hz⟩ := hfail μ hμ R p j hj _ le_rfl
  exact ⟨he,fun z hzg => ⟨fun ⟨s,hs,_⟩ => hn s hs,(hz z hzg).2⟩⟩

/-- Corollary 4.3 together with a basis whose frontiers are high regular
levels. The conclusion holds for the original, unmodified Φ. -/
theorem corollary_4_3_sheaf (hw : w.Kahler) (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    letI := h.complex ∞
    let Y := supportOf A D
    let F := (WeilFrames.choose A hd).frames
    let L := F.bundle h
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    (∀ x ∈ U \ Y, (complexHessian n Φ x).PosSemidef) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    ∀ {R : Type} (p : Flat.NeighborhoodCocycleExtension Y Z t R)
      (j : R → X) (hj : ∀ i, p.domain i ⊆ F.W (j i)),
      let P := Line.onY h (supportAnalytic A D) (Flat.comparison L p j hj) p.covers
      ∀ z : Line.H0 (P 0), Line.Generates z → Line.InfiniteType z →
      ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
        (∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
        (∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
          let S := levelSet Φ (V \ Y) s
          S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
            LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S) ∧
        ∃ s, IsLeviFlatBasis h Φ V Y s := by
  let := h.charted
  let := h.complex ∞
  intro _ _ _ hs hp ht hb hg R p j hj P z hz hi
  obtain ⟨τ,he⟩ := Line.center_exists z hz
  exact corollary_4_3_Weil h w hd (t := t) hw hne hY hU hu hs hp ht hb hg
    p j hj τ ((Line.infinite_iff hz τ he).mp hi)

end DivisorNeighborhoods.VersionSeven
