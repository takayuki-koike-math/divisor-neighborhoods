module

public import Bridges.TraceOrientedLevelV7

/-!
# Boundary half-balls for the sublevel problems of Lemma 2.3

Use the same oriented charts as in boundary Stokes. In the marked
coordinate the strict sublevel is on the positive side of the face.
The local volume formula therefore uses the original Kähler measure.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral
open ANNS.ChapterIII ComplexTangent Kahler Kahler.Boundary Set MeasureTheory
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

local notation "Box" => ANNS.BoxFormStokes.Model

namespace OrientedLevel

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [ChartedSpace (Box r) X] {μ : Measure X}
    {k : Background (H n) X} {U : Set X} {P : SteinPotential n U} {l : ℕ}
    (A : OrientedLevel r μ k P l)

/-- The adapted atlas presents the same volume for the scalar divergence
operator and for the boundary integrals. -/
theorem hasVolume (hd : 2 * Fintype.card (Fin n) = r+1) :
    A.domain.HasVolume A.atlas.cover k μ := by
  have hn : (r+1)/2 = n := by rw [Fintype.card_fin] at hd; omega
  intro j u hc hk hs
  rw [A.atlas.volume_eq j u hc hk hs]
  apply setIntegral_congr_fun (A.atlas.d j).open_target.measurableSet
  intro y hy
  dsimp only
  rw [A.density,A.domain.coefficient_eq A.atlas.cover _ j hy,hn]

/-- A ball centered at a boundary point in which one coordinate cuts out
the whole sublevel and the closed ball stays in the chart. -/
theorem half_ball {x : X} (hx : x ∈ frontier (P.sublevel l)) :
    ∃ (j : A.atlas.J) (i : Fin (r+1)) (R : ℝ),
      x ∈ (A.atlas.d j).source ∧ (A.atlas.d j x) i = 0 ∧ 0 < R ∧
      Metric.closedBall (A.atlas.d j x) R ⊆ (A.atlas.d j).target ∧
      ∀ z ∈ Metric.ball (A.atlas.d j x) R, (A.atlas.d j).symm z ∈ P.sublevel l ↔ 0 < z i := by
  have hf : capped P l x = P.levels l :=
    frontier_lt_subset_eq (capped_continuous P l) (continuous_const (y := P.levels l))
      ((capped_strict P l).symm ▸ hx)
  obtain ⟨j,hj⟩ := A.atlas.cover.covers x
  let e := A.atlas.d j
  have hy := e.map_source hj
  have h := A.atlas.marked j (e x) hy
  rw [e.left_inv hj,hf] at h
  cases hkind : A.atlas.region.kind j with
  | inside | outside =>
    rw [hkind] at h
    exact (lt_irrefl _ h).elim
  | boundary i =>
    rw [hkind] at h
    change e x i = P.levels l - P.levels l at h
    obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds hy)
    refine ⟨j,i,R,hj,h.trans (sub_self _),hR,hb,?_⟩
    intro z hz
    have hm := A.atlas.marked j z (hb (Metric.ball_subset_closedBall hz))
    rw [hkind] at hm
    change z i = P.levels l - capped P l (e.symm z) at hm
    rw [← capped_strict P l,mem_ofPred_eq,hm,sub_pos]

end OrientedLevel
end DivisorNeighborhoods.Trace.Tensor
