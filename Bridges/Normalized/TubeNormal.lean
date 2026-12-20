module

public import Bridges.Normalized.DiskInteriors
public import ANNSUeda.Suspension.NormalChern
public import ANNS.ChapterII.FlatChernNatural

/-!
# The first Chern class of the normal line on the selected curve

Use the biholomorphic identification near the curve from StripMarking.
The transverse derivatives in the transported strip charts are the
pullback of the ANNS normal coordinate cocycle. Naturality brings the
vanishing of its integral Chern class to the curve in the open tube.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

open ANNS.ChapterII.ContinuousAtlas MarkedFiber

local notation "I" => 𝓘(ℂ,ℂ × ℂ)

variable {z : Circle} [ChartedSpace (ℂ × ℂ) (Fiber z)]

/-- Use transverse coordinates pulled back by a biholomorphism of pairs.
Vanishing in integral cohomology suffices for degree zero. -/
def NormalChernZero (z : Circle) [ChartedSpace (ℂ × ℂ) (Fiber z)] : Prop :=
  let S := model z
  let C := tubes.curve z
  letI : CompactSpace C := isCompact_iff_compactSpace.mp (tubes.square z).geometry.1
  ∃ e : OpenPartialHomeomorph (Fiber z) S.Surface,
    ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
    C ⊆ e.source ∧ S.center ⊆ e.target ∧
    (∀ x ∈ e.source, x ∈ C ↔ e x ∈ S.center) ∧
    ∃ f : C(↥C,↥S.center), (∀ x, (f x).val = e x.val) ∧
      let N := S.normalCoordinates.pullback f
      (∀ a b x, x ∈ N.U a → x ∈ N.U b →
        (N.transition a b x : ℂ) = deriv (S.change (S.chart b (e x.val)) (S.chart a (e x.val))) 0) ∧
      chern (X := TopCat.of C) N = 0

theorem normal_chern (h : Matches (tubes.curve z) z) : NormalChernZero z := by
  let S := model z
  let Y := tubes.curve z
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (tubes.square z).geometry.1
  obtain ⟨e,hf,hg,hY,hS,he⟩ := h
  have hc : Continuous (fun x : Y => e x.val) :=
    e.continuousOn.comp_continuous continuous_subtypeVal (fun x => hY x.property)
  let f : C(↥Y,↥S.center) :=
    ⟨fun x => ⟨e x.val,(he _ (hY x.property)).mp x.property⟩,hc.subtype_mk _⟩
  refine ⟨e,hf,hg,hY,hS,he,f,fun _ => rfl,?_,?_⟩
  · intro a b x ha hb
    exact S.normal_derivative (x := f x) ha hb
  · have eq := pull_chern (TopCat.ofHom f) S.normalCoordinates
    rw [S.normal_chern,map_zero] at eq
    exact eq

end DivisorNeighborhoods.Gamma.Family.Tubes
