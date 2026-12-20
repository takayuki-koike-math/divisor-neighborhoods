module

public import ANNS.ChapterIII.UnitaryLineExtension
public import Bridges.FlatExtensionV7

/-!
# The flat extension in v7, lines 288–296, from ANNS II.3.117 and III.2.123

Retain the chosen unitary flat structure on [D]|Y. The compact extension
theorem supplies the open cover, its circle transitions and the restriction
isomorphism. The comparison line, the generator and the arguments on the
punctured neighborhood are the ones used for the fixed extension in v7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open Lecture.Line.Unitary
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6400

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}
    (u : DivisorFlat h hd) (hY : IsCompact (supportOf A D))

namespace CompactFlat

abbrev J (A : ComplexGeometry.Atlas X) (D : Weil.Divisor A.object) :=
  Neighborhood.ideal A (supportOf A D) 0

/-- Choose once, before the potential, estimates or extension order. -/
def data : UnitaryLine.Extension (J A D) u :=
  Classical.choice (UnitaryLine.exists_extension (J A D) u
    ((Neighborhood.support (supportAnalytic A D) 0).symm ▸ hY))

abbrev patches := (data h hd u hY).W

theorem covers : supportOf A D ⊆ ⋃ i, patches h hd u hY i :=
  (Neighborhood.support (supportAnalytic A D) 0).symm.le.trans (data h hd u hY).cover

/-- View exactly the same transitions in the convention of the comparison line. -/
def transitions : Ueda.Flat.Cocycle (patches h hd u hY) :=
  let E := data h hd u hY
  ⟨fun i j => ⟨fun x => E.g i j x.val,E.lc i j⟩,E.law⟩

theorem transition_apply (i j : (data h hd u hY).I) (x : X)
    (hi : x ∈ patches h hd u hY i) (hj : x ∈ patches h hd u hY j) :
    (transitions h hd u hY).toComplex _ i j x = ((data h hd u hY).g i j x : ℂ) :=
  (transitions h hd u hY).toComplex_on _ i j x hi hj

abbrev traceSystem :=
  systemOfFlat h (supportAnalytic A D) (data h hd u hY).opened
    (covers h hd u hY) (transitions h hd u hY)

/-- The quotient-ring restriction in the v7 comparison line has the
same sections as the restriction obtained by ANNS holomorphic descent. -/
theorem trace_eq (i j : (data h hd u hY).I) {T : TopologicalSpace.Opens (J A D).base}
    (hi : T ≤ (traceSystem h hd u hY).U i) (hj : T ≤ (traceSystem h hd u hY).U j) :
    (traceSystem h hd u hY).atlas.g i j hi hj =
      (UnitaryLine.center (J A D) u (data h hd u hY)).g i j hi hj := by
  apply center_ext (A := A) (Y := supportOf A D) (supportAnalytic A D) (T := T)
  intro p
  let E := data h hd u hY
  exact (transition_value h (supportAnalytic A D) E.opened (covers h hd u hY)
    (transitions h hd u hY) i j hi hj p).trans
    ((transition_apply h hd u hY i j p.val.val (hi p.property) (hj p.property)).trans
      (UnitaryLine.lineValue (J A D).object E.restricted E.restricted_flat i j hi hj p).symm)

/-- Identify the extended line in the flat frames originally specified on Y. -/
def identify :
    Line.onFlat h (supportAnalytic A D) (data h hd u hY).opened (covers h hd u hY)
      (transitions h hd u hY) 0 ≅ Line.onDivisor h hd 0 :=
  let E := data h hd u hY
  let hy := supportAnalytic A D
  UnitaryLine.frameIso u.frames.line (traceSystem h hd u hY).atlas E.f
    (UnitaryLine.refines (J A D) u E)
    (fun i j _ hi hj => (trace_eq h hd u hY i j hi hj).trans
      (UnitaryLine.trace_section (J A D) u E (center_space hy) (center_reduced hy) i j hi hj))

def sectionZero :=
  comparisonGenerator h hd (data h hd u hY).opened (covers h hd u hY)
    (transitions h hd u hY) (identify h hd u hY)

theorem sectionZero_generates : Line.Generates (sectionZero h hd u hY) :=
  comparisonGenerator_generates h hd _ _ _ (identify h hd u hY)

end CompactFlat

open CompactFlat

/-- The flat extension, restriction isomorphism and chosen generator of v7.
No regularity of the compact reduced support is needed. -/
theorem flat_extension_of_compact_v7 :
    let E := data h hd u hY
    supportOf A D ⊆ E.domain.carrier ∧
    SpaceBundle.Flat.definition_2_123 (A.openAtlas E.domain).object
      (E.ambient A).moduleSheaf 1 ∧
    ∃ e : Line.onFlat h (supportAnalytic A D) E.opened (covers h hd u hY)
        (transitions h hd u hY) 0 ≅ Line.onDivisor h hd 0,
      Line.Generates (comparisonGenerator h hd E.opened (covers h hd u hY)
        (transitions h hd u hY) e) :=
  ⟨covers h hd u hY,⟨(data h hd u hY).ambientFlat A⟩,identify h hd u hY,
    sectionZero_generates h hd u hY⟩

/-- Theorem 1.3 (1) from the flat structure on the reduced support.
The extension and the generating section are constructed using II.3.117. -/
theorem theorem_1_3_1_of_compact_v7 (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    let ho := (data h hd u hY).opened
    let hc := covers h hd u hY
    let b := transitions h hd u hY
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
hypothesis on all orders of this line, as in v7. -/
theorem corollary_4_3_of_compact_v7 (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U)
    (hi : InfiniteComparison h hd (data h hd u hY).opened
      (covers h hd u hY) (transitions h hd u hY)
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
