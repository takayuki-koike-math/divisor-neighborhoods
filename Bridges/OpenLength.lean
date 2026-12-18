module

public import Bridges.OpenRestriction

/-!
# The unit ball on an open Kähler neighborhood

Lemma 4.1 works with lengths specified near the centers. For the proof
on the original manifold we only extend these scalar tests away from
their domains. On the neighborhood the test and both constants in
(4.5) are unchanged.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Shrink
open Filter Set Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Coefficients
variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : TopologicalSpace.Opens M} {x y : O}

/-- Auxiliary function for measuring vectors in an ambient chart. -/
def size (l : Length E y) (z : M) (v : E) : ℝ := by
  classical
  exact if hz : z ∈ O then l.size ⟨z,hz⟩ v else 0

theorem size_apply (l : Length E y) (x : O) (v : E) :
    size l x.val v = l.size x v := by
  simp [size,x.property]

def length (l : Length E y) : Length E y.val where
  size := size l
  continuous v hv := by
    have he := O.isOpenEmbedding'.prodMap (Topology.IsOpenEmbedding.id (X := E))
    change Tendsto (fun p : M × E => size l p.1 p.2) (𝓝 (y.val,v)) (𝓝 (size l y.val v))
    have ht : map (Prod.map (Subtype.val : O → M) (id : E → E)) (𝓝 (y,v)) =
        𝓝 (y.val,v) := he.map_nhds_eq (y,v)
    rw [← ht,tendsto_map'_iff,size_apply]
    have hh : (fun p : M × E => size l p.1 p.2) ∘
        Prod.map (Subtype.val : O → M) (id : E → E) =
        fun p : O × E => l.size p.1 p.2 :=
      funext fun _ => size_apply l _ _
    rw [hh]
    exact l.continuous v hv
  positive v hv := by rw [size_apply]; exact l.positive v hv
  homogeneous := by
    rw [← O.isOpenEmbedding'.map_nhds_eq y,eventually_map]
    filter_upwards [l.homogeneous] with x hx
    intro v c hc
    rw [size_apply,size_apply]
    exact hx _ _ hc

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ChartedSpace E M]

theorem operator (k : Background E O) (f : M → ℝ)
    (hy : x.val ∈ (chartAt E y.val).source) (b c : ℝ)
    (hg : ∀ v : E, (length (k.length y)).size x.val v ≤ 1 →
      ‖fderiv ℝ (localFn E f y.val) (chartAt E y.val x.val) v‖ ^ 2 ≤ b)
    (ht : ∀ v : Fin 2 → E, (∀ i, (length (k.length y)).size x.val (v i) ≤ 1) →
      ‖Connection.ddc (localFn E f y.val) (chartAt E y.val x.val) v‖ ≤ c) :
    operatorBounds k (f ∘ Subtype.val) y x b c := by
  have he := germ E (x := x) (y := y) f hy
  have hb (v : E) : (length (k.length y)).size x.val v = (k.length y).size x v :=
    size_apply _ _ _
  refine ⟨fun v hv => ?_,fun v hv => ?_⟩
  · rw [he.fderiv_eq]
    exact hg v ((hb v).symm ▸ hv)
  · rw [Connection.ddc_congr he]
    exact ht v fun i => (hb _).symm ▸ hv i

end DivisorNeighborhoods.Shrink
