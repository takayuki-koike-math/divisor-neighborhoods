module

public import Bridges.BetaNeighborhood
public import Bridges.TraceChernExact

/-!
# Application of the equality case of Theorem 1.1

A smooth flat presentation near the support suffices for the curvature
pairing to vanish. Theorem 1.1 then gives unitary holomorphic frames on
the entire domain and a basis with smooth Levi-flat boundary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 6000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure n)
    (D : Weil.Divisor A.object) (Ω : TopologicalSpace.Opens X)

local notation "hΩ" => (OnOpen.pure n Ω)

/-- Holomorphic unitary flatness on the specified open set. -/
def FlatOn (hdD : Weil.Effective D) : Prop :=
  letI := p.charted
  letI := p.complex ∞
  let W := Lecture.WeilFrames.choose A hdD
  let Lₓ := W.frames.bundle p
  letI := (hΩ).charted
  letI := (hΩ).complex ∞
  Nonempty (UnitaryFrames (OnOpen.restrictLine Ω Lₓ))

/-- The neighborhood condition defining class (β) for a curve. -/
def FlatNear (hdD : Weil.Effective D) : Prop :=
  ∃ V : TopologicalSpace.Opens X, Lecture.supportOf A D ⊆ V ∧ FlatOn p D V hdD

/-- The basis in Theorem 1.1, with both regularity and Levi-flatness. -/
def LeviBasis (Y : Set X) : Prop :=
  letI := p.charted
  letI := p.complex ∞
  (𝓝ˢ (Shrink.inside Ω Y)).HasBasis (fun O : Set Ω => IsOpen O ∧ IsConnected O ∧
    Shrink.inside Ω Y ⊆ O ∧ IsCompact (closure O) ∧ IsCompact (frontier O) ∧
    SmoothHypersurface (OnOpen.complexAtlas n Ω) (frontier O) ∧
    LeviLeaf.Flat (OnOpen.complexAtlas n Ω) (frontier O)) id

/-- The precise domain condition from the paragraph following Theorem 1.1. -/
def HasPseudoconvexNeighborhood (Y : Set X) : Prop :=
  letI := p.charted
  ∃ V : TopologicalSpace.Opens X, Y ⊆ V ∧ IsConnected (V : Set X) ∧
    IsCompact (closure (V : Set X)) ∧ (closure (V : Set X))ᶜ.Nonempty ∧
    LocallyPseudoconvex n V

variable [ConnectedSpace X]

/-- Use the closed current and metric produced by Theorem 1.1 for the
vanishing calculation, so no divisor integral or reference metric is
part of the input. -/
theorem flat_and_levi_of_smoothFlatNear (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X}, kX.IsKahler →
    SmoothFlatNear ((Lecture.WeilFrames.choose A hdD).frames.bundle p)
      (Lecture.supportOf A D) →
    LocallyPseudoconvex n Ω → FlatOn p D Ω hdD ∧ LeviBasis p Ω (Lecture.supportOf A D) := by
  let := p.charted
  let := p.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  intro kX hkX s hp
  have H₁ := theorem_1_1_v7_complete p D Ω hn hdD hk hy hi hc hkΩ he hkX hp
  let W := Lecture.WeilFrames.choose A hdD
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let hd : 2 * Fintype.card (Fin n) = 2*n-1+1 := by rw [Fintype.card_fin]; omega
  let G := (Ambient.realize hkX hd).some
  let := G.charts
  let := G.smooth
  let := G.finite
  let := (hΩ).charted
  let := (hΩ).complex ∞
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let hne : Nonempty Ω := nonempty_coe_sort.mpr hc.nonempty
  obtain ⟨κ,_,m,_,_,_,_,_,_,_,_,_,_,TD,_,_,TX,hpush,_,hclosed,⟨g⟩,_,_,hfinal⟩ := H₁
  have hq := qOmega_zero_of_smoothFlatNear G.domain G.cover hkX hd G.volume hne m
    W.cover hk s hpush hclosed g
  exact ⟨(hfinal g).2.1.mp hq,(hfinal g).2.2.1 hq⟩

/-- Apply the preceding implication on the given pseudoconvex domain.
For the reverse direction shrink a flat neighborhood by a sublevel
component, including the exterior condition. -/
theorem classBeta_iff_of_smoothFlatNear (hn : 2 ≤ n) (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D)) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X}, kX.IsKahler →
    SmoothFlatNear ((Lecture.WeilFrames.choose A hdD).frames.bundle p)
      (Lecture.supportOf A D) →
    (FlatNear p D hdD ↔ HasPseudoconvexNeighborhood p (Lecture.supportOf A D)) := by
  intro kX hkX s
  constructor
  · rintro ⟨V,hi,hf⟩
    exact pseudoconvex_of_flat p D V hdD hk hy hi hf
  · rintro ⟨V,hi,hc,hkV,he,hp⟩
    exact ⟨V,hi,(flat_and_levi_of_smoothFlatNear p D V hn hdD hk hy hi hc hkV he hkX s hp).1⟩

end DivisorNeighborhoods.Trace
