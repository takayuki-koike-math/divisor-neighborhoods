module

public import Bridges.TraceLevelChartsV7
public import Bridges.UniqueVolume
public import Bridges.MarkedFace

/-!
# Adapted volume charts for the Stein sublevels in Lemma 2.3

Use the regular defining function to refine the ambient real atlas.
Transport the same Kähler measure through this refinement.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral ANNS.ManifoldExteriorDerivative
open Kahler Exterior Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

local notation "Box" => ANNS.BoxFormStokes.Model

open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler.Boundary
namespace Tensor

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Domain (H n) c (id : X → X)) (C : OrientedCover c)
    {k : Background (H n) X}
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)
    {U : Set X} (P : SteinPotential n U) (l : ℕ)

/-- The boundary atlas, with its density given by the ambient volume form. -/
structure OrientedLevel (r : ℕ) [ChartedSpace (Box r) X] (μ : Measure X)
    (k : Background (H n) X) (P : SteinPotential n U) (l : ℕ) where
  atlas : Faces.Charts r μ (capped P l) (P.levels l)
  domain : Domain (H n) atlas.d (id : X → X)
  density : atlas.v = topIn id atlas.d (volumeField k id n)

include hk hd hv in
theorem oriented_level : Nonempty (OrientedLevel r μ k P l) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have hdim : Module.finrank ℂ (H n) = n := by simp [H]
  have hd' : 2 * Module.finrank ℂ (H n) = r+1 := by rwa [hdim,← Fintype.card_fin n]
  have hρ : Regular (H n) (id : X → X) (capped P l) :=
    fun x => Coordinates.smooth_pull (capped_smooth P l x)
  have hp := N.volume_pos C hd' continuous_id hk hv
  obtain ⟨d,D,V,R,hmark,hpos⟩ :=
    refine_cover N C continuous_id hρ hd (capped_regular P l) hp
  let a := volumeField k (id : X → X) (Module.finrank ℂ (H n))
  have hc := V.continuous_volume D continuous_id hk (Module.finrank ℂ (H n))
  have ht : VolumeCharts d volume μ (topIn id d a) :=
    VolumeCharts.transport C N V (N.charts C hd' hv)
      (N.continuous_volume C continuous_id hk _) hc hp hpos
  have he : topIn id d a = topIn id d (volumeField k id n) := by
    unfold a
    rw [hdim]
  exact ⟨⟨⟨X,d,D,R,hmark,topIn id d a,ht,hc,hpos⟩,V,he⟩⟩

end Tensor
end DivisorNeighborhoods.Trace
