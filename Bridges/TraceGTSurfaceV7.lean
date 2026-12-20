module

public import Bridges.TraceSurfaceProofV7
public import Bridges.TraceGTSublevelV7

/-!
# The sign and equality case for the classical self-intersection in v7
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 430000

open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior

open AnalyticGeometry
set_option maxRecDepth 6000

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure 2) (D : Intersection.Cycle A.object)
    (Ω : TopologicalSpace.Opens X)
local notation "hΩ" => (OnOpen.pure 2 Ω)

theorem theorem_1_1_surface_v7_complete (hdD : Weil.Effective D.val)
    (hy : IsConnected (Lecture.supportOf A D.val)) (hi : Lecture.supportOf A D.val ⊆ Ω)
    (hc : IsConnected (Ω : Set X)) (hkΩ : IsCompact (closure (Ω : Set X)))
    (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    letI := p.charted
    letI := p.complex ∞
    letI : LocallyCompactSpace X := A.locallyCompact
    letI : SigmaCompactSpace X := inferInstance
    ∀ {kX : Kahler.Background (H 2) X} (_hkX : kX.IsKahler),
    LocallyPseudoconvex 2 Ω →
    let W := Lecture.WeilFrames.choose A hdD
    let Lₓ := W.frames.bundle p
    letI := (hΩ).charted
    letI := (hΩ).complex ∞
    let L := OnOpen.restrictLine Ω Lₓ
    let q := Surface.selfIntersection p D
    q ≤ 0 ∧ (q = 0 ↔ Nonempty (UnitaryFrames L)) := by
  let := p.charted
  let := p.complex ∞
  let : LocallyCompactSpace X := A.locallyCompact
  intro kX hkX hp W Lₓ L
  have H := theorem_1_1_surface_v7 p D Ω hdD hy hi hc hkΩ he hkX hp
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let hd : 2 * Fintype.card (Fin 2) = 2*2-1+1 := by decide
  let G := (Ambient.realize hkX hd).some
  let := G.charts
  let := G.smooth
  let μ := G.μ
  let := G.finite
  let := (hΩ).charted
  let := (hΩ).complex ∞
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let ν := μ.comap (Subtype.val : Ω → X)
  let : IsFiniteMeasure ν := finite_volume μ Ω hkΩ
  obtain ⟨κ,hω,F,s,P,h⟩ := H
  obtain ⟨m,g,K,a,R₀,hK,hZ,hg,hR₀,hcl,hT,TD,hTD,TX,hpush,hclosed,hmetric,hq,hfinal⟩ := h
  apply hfinal
  intro u _ j
  exact Tensor.frontier_smoothness_v7 F G.domain G.cover hkX hd G.volume (by decide) (P j) _

end DivisorNeighborhoods.Trace
