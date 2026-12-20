module

public import Bridges.ProofV7Statement
public import Bridges.FlatBundleV7
public import Bridges.FlatCenterV7
public import Bridges.FlatDivisorV7

/-!
# Unitary flat extension in Theorem 1.3 (1) and Corollary 4.3

Start with the chosen flat structure on [D]|Y. From the deformation
retraction cited in the introduction of v7 we use its continuous endpoint.
Pulling back the locally constant transitions gives the flat extension.
The identification in the given frames fixes a generator on Y.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 6400

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

open Lecture.Line.Unitary

/-- The prescribed unitary flat structure on the restriction of the divisor
line to the reduced support. No smoothness of the support is assumed. -/
abbrev DivisorFlat :=
  SpaceBundle.Flat.Structure (Neighborhood.ideal A (supportOf A D) 0).object
    (Line.onDivisor h hd 0) 1

variable (u : DivisorFlat h hd) (r : Retraction (supportOf A D))

/-- In the comparison line the identification of the restricted extension
with [D]|Y gives the generating section used at order zero. -/
def initialSection :
    Line.H0 (Line.comparisonModule h hd (patches_open (supportAnalytic A D) u r)
      (patches_cover (supportAnalytic A D) u r) (Line.Unitary.extend (supportAnalytic A D) u r) 0) :=
  comparisonGenerator h hd _ _ _ (restrictionIso h (supportAnalytic A D) u r)

theorem initialSection_generates : Line.Generates (initialSection h hd u r) :=
  comparisonGenerator_generates h hd _ _ _ (restrictionIso h (supportAnalytic A D) u r)

/-- Existence from ANNS III.2.123 and the endpoint of the retraction.
The flat cocycle covers the entire chosen open neighborhood. -/
theorem flat_extension_v7 (hf : SpaceBundle.Flat.definition_2_123
    (Neighborhood.ideal A (supportOf A D) 0).object (Line.onDivisor h hd 0) 1)
    (r : Retraction (supportOf A D)) :
    ∃ (I : Type) (W : I → Set X) (ho : ∀ i, IsOpen (W i))
      (hc : supportOf A D ⊆ ⋃ i, W i) (b : Ueda.Flat.Cocycle W),
      ∃ he : (⋃ i, W i) = (r.domain : Set X),
      SpaceBundle.Flat.definition_2_123 (A.openAtlas r.domain).object
        (onDomain h ho b r.domain he) 1 ∧
      ∃ e : Line.onFlat h (supportAnalytic A D) ho hc b 0 ≅ Line.onDivisor h hd 0,
        Line.Generates (comparisonGenerator h hd ho hc b e) := by
  obtain ⟨v⟩ := hf
  let hy := supportAnalytic A D
  exact ⟨v.frames.I,patches hy v r,patches_open hy v r,patches_cover hy v r,extend hy v r,
    neighborhood hy v r,⟨flatOnDomain h _ _ _ _⟩,restrictionIso h hy v r,
    initialSection_generates h hd v r⟩

/-- Theorem 1.3 (1) with the extension and the initial section constructed
from the flat structure and the retraction of the neighborhood. -/
theorem theorem_1_3_1_of_retraction_v7 (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    let hy := supportAnalytic A D
    let ho := patches_open hy u r
    let hc := patches_cover hy u r
    let b := extend hy u r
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
          Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = initialSection h hd u r :=
  theorem_1_3_1_v7 h hd hn hne hk hY hcY hU hu _ _ _ (initialSection h hd u r)
    (initialSection_generates h hd u r)

/-- Corollary 4.3 for the same comparison line. Infinite type is the
hypothesis on all orders of this line, as in v7. -/
theorem corollary_4_3_of_retraction_v7 (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U)
    (hi : InfiniteComparison h hd (patches_open (supportAnalytic A D) u r)
      (patches_cover (supportAnalytic A D) u r) (Line.Unitary.extend (supportAnalytic A D) u r)
      (initialSection h hd u r)) :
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
  corollary_4_3_v7 h hd hn hne hk hY hcY hU hu _ _ _ (initialSection h hd u r)
    (initialSection_generates h hd u r) hi

end DivisorNeighborhoods.VersionSeven
