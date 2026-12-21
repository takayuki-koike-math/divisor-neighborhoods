module

public import Bridges.Compact.CompactTrace
public import Bridges.Compact.CompactPhase

/-!
# Theorem 1.3 (1) and Corollary 4.3 from the flat structure on the compact support

Use the extended line and its local frames to fix the comparison and
its initial generating section. The estimates and the finite neighborhoods
are those of the statements for an arbitrary fixed extension.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open Lecture.Line.Unitary
open ANNS.ChapterIV.JetTopology.ComparisonLine
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 6400

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}
    (u : DivisorFlat h hd) (hY : IsCompact (supportOf A D))

namespace CompactFlat

abbrev chosen := frames h hd (data h hd u hY)

/-- The flat class restricts to the class specified on the support. -/
theorem chosen_restricts :
    onSupport (supportAnalytic A D) hY (data h hd u hY).contains
      (framePhase (chosen h hd u hY)) = framePhase u :=
  frameRestriction (supportAnalytic A D) hY (D := divisor h hd)
    (data h hd u hY) (chosen h hd u hY) u

def sectionZero :=
  comparisonGenerator h hd (opened (chosen h hd u hY)) (covers h hd (data h hd u hY))
    (transitions (chosen h hd u hY)) (identify h hd (data h hd u hY))

theorem sectionZero_generates : Line.Generates (sectionZero h hd u hY) :=
  comparisonGenerator_generates h hd _ _ _ (identify h hd (data h hd u hY))

end CompactFlat

open CompactFlat

/-- The open neighborhood, flat structure, identification and generator
in the definition of the comparison line. The support may be singular. -/
theorem flat_extension_of_compact :
    let a := data h hd u hY
    let v := chosen h hd u hY
    supportOf A D ⊆ a.V.carrier ∧
    (⋃ i, patches v i) = a.V.carrier ∧
    SpaceBundle.Flat.definition_2_123 (A.object.restrict a.V) a.L.val 1 ∧
    onSupport (supportAnalytic A D) hY a.contains (framePhase v) = framePhase u ∧
    ∃ e : Line.onFlat h (supportAnalytic A D) (opened v) (covers h hd a)
        (transitions v) 0 ≅ Line.onDivisor h hd 0,
      Line.Generates (comparisonGenerator h hd (opened v) (covers h hd a) (transitions v) e) :=
  ⟨inside h hd (data h hd u hY),neighborhood (chosen h hd u hY),(data h hd u hY).unitary,
    chosen_restricts h hd u hY,identify h hd (data h hd u hY),sectionZero_generates h hd u hY⟩

/-- Theorem 1.3 (1) from the chosen flat structure on the reduced support. -/
theorem theorem_1_3_1_of_compact (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    let ho := opened (chosen h hd u hY)
    let hc := covers h hd (data h hd u hY)
    let b := transitions (chosen h hd u hY)
    let Y := supportOf A D
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY.isClosed⟩
    let g := Atlas.open_pure h P
    letI := h.charted
    letI := g.charted
    let F := WeilFrames.choose A hd
    let near := comap (Subtype.val : P → X) (𝓝ˢ Y)
    ∀ (H₀ : Reference (F.frames.bundle h)) (Φ : P → ℝ),
      ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ → Plurisubharmonic g Φ univ →
      Tendsto Φ near atTop → (∀ x, 2 ≤ (complexHessian n Φ x).rank) → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in near,
        Φ x ≤ B * H₀.radius F.cover (F.frames.equations h) x.val ^ (-β)) →
      ∃ m : ℕ, 1 ≤ m ∧
        ¬ ∃ τ : Line.H0 (Line.comparisonModule h hd ho hc b m),
          Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = sectionZero h hd u hY :=
  theorem_1_3_1_v7 h hd hn hne hk hY hcY hU hu _ _ _ (sectionZero h hd u hY)
    (sectionZero_generates h hd u hY)

/-- Corollary 4.3 for the same comparison line. Infinite type is the
hypothesis on all orders of this line, as in the paper. -/
theorem corollary_4_3_of_compact (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U)
    (hi : InfiniteComparison h hd (opened (chosen h hd u hY))
      (covers h hd (data h hd u hY)) (transitions (chosen h hd u hY))
      (sectionZero h hd u hY)) :
    letI := h.charted
    let Y := supportOf A D
    let F := WeilFrames.choose A hd
    ∀ H₀ : Reference (F.frames.bundle h),
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y,
      Φ x ≤ B * H₀.radius F.cover (F.frames.equations h) x ^ (-β)) →
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      (∀ x ∈ V \ Y, (complexHessian n Φ x).rank ≤ 1) ∧
      ∀ᶠ s : ℝ in atTop, RegularValue (H n) Φ (V \ Y) s →
        let S := levelSet Φ (V \ Y) s
        S.Nonempty ∧ IsCompact S ∧ LeviLeaf.SmoothHypersurface A S ∧
          LeviLeaf.Flat A S ∧ LeviLeaf.Involutive A S :=
  corollary_4_3_v7 h hd hn hne hk hY hcY hU hu _ _ _ (sectionZero h hd u hY)
    (sectionZero_generates h hd u hY) hi

end DivisorNeighborhoods.VersionSeven

