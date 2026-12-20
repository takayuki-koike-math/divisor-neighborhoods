module

public import Bridges.Normalized.ChartPull
public import Bridges.Normalized.MarkedModel
public import Bridges.Normalized.UedaPotential

/-!
# Applying the marked suspension criterion to the given surface

Only neighborhoods of the curves need agree. The two directions of the
identification are both used when comparing the first obstructed order.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

namespace MarkedFiber

local notation "I" => 𝓘(ℂ,ℂ × ℂ)

/-- A comparison along the entire zero section, with no assumption on
the size or shape of the boundary of the fiber. -/
def Matches {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    (C : Set X) (z : Circle) : Prop :=
  ∃ e : OpenPartialHomeomorph X (model z).Surface,
    ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
    C ⊆ e.source ∧ (model z).center ⊆ e.target ∧
    ∀ x ∈ e.source, x ∈ C ↔ e x ∈ (model z).center

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold I ∞ X] {C : Set X} {z : Circle}

theorem Matches.order (h : Matches C z) (n : ℕ) :
    HasOrder C n ↔ HasOrder (model z).center n := by
  obtain ⟨e,he,hi,hC,hD,heq⟩ := h
  refine ⟨pull_order e.symm hi he hD ?_,pull_order e he hi hC heq⟩
  intro y hy
  have hv := (heq _ (e.map_target hy)).symm
  rw [e.right_inv hy] at hv
  exact hv

theorem Matches.finite_iff (h : Matches C z) (m : ℕ) :
    FiniteType C m ↔ FiniteType (model z).center m := by
  unfold FiniteType
  rw [h.order,h.order]

theorem Matches.finite (h : Matches C z) (hz : RootParameter z) :
    ∃! m, FiniteType C m := by
  simp only [h.finite_iff]
  exact finite_model z hz

end

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- In the last paragraph of §3, a linearizing coordinate would give a
flat neighborhood, excluded by the already constructed neighborhood basis. -/
theorem Matches.not_linearizable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] {C : Set X} {z : Circle}
    (h : Matches C z) (hs : Smooth C) (hn : ¬ FlatNeighborhood C) :
    ¬ Linearizable z := by
  obtain ⟨e,he,hi,hC,_,heq⟩ := h
  exact fun hl => hn (flat_of_system hs
    (pull_linear e he hi hC heq (linear_system z hl)))

end MarkedFiber
end DivisorNeighborhoods.Gamma
