module

public import Bridges.OpenRestriction

/-!
# The divisor and metric after shrinking

The holomorphic frame functions and smooth coefficients restrict by
composition. The comparison of radii works for any choice of covering
index in the two bundles.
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

variable {E M J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {W : J → Set M}
    {Y : Set M} {L : Flat.LineCocycle (E := E) W}
    (O : TopologicalSpace.Opens M)

def line (L : Flat.LineCocycle (E := E) W) :
    Flat.LineCocycle (E := E) (fun i => inside O (W i)) where
  isOpen i := (L.isOpen i).preimage continuous_subtypeVal
  g i j := L.g i j ∘ Subtype.val
  hol i j := (L.hol i j).comp contMDiff_subtypeVal.contMDiffOn Subset.rfl
  ne i j x hx := L.ne i j x.val hx
  law i j k x hx := L.law i j k x.val hx

def equations (D : Equations Y L) : Equations (inside O Y) (line O L) where
  w i := D.w i ∘ Subtype.val
  hol i := (D.hol i).comp contMDiff_subtypeVal.contMDiffOn Subset.rfl
  equation i j x hx := D.equation i j x.val hx
  support i x hx := D.support i x.val hx
  nonzero i x hx hy := by
    intro hz
    apply D.nonzero i x.val hx hy
    rw [← O.isOpenEmbedding'.map_nhds_eq x,eventually_map]
    exact hz

theorem covers (cover : ∀ x : M, ∃ i, x ∈ W i) :
    ∀ x : O, ∃ i, x ∈ inside O (W i) :=
  fun x => cover x.val

variable [NormedSpace ℝ E]

def reference (H : Reference L) : Reference (line O L) where
  r i := H.r i ∘ Subtype.val
  pos i x hx := H.pos i x.val hx
  smooth i := (H.smooth i).comp contMDiff_subtypeVal.contMDiffOn Subset.rfl
  change i j x hx := H.change i j x.val hx

variable (cover : ∀ x : M, ∃ i, x ∈ W i) (D : Equations Y L) (H : Reference L)

theorem radius :
    (reference O H).radius (covers O cover) (equations O D) = H.radius cover D ∘ Subtype.val := by
  funext x
  obtain ⟨i,hi⟩ := cover x.val
  have hi' : x ∈ inside O (W i) := hi
  have he : (reference O H).radius (covers O cover) (equations O D) x ^ 2 =
      H.radius cover D x.val ^ 2 := by
    exact ((reference O H).radius_sq (covers O cover) (equations O D) (i := i) hi').trans
      (H.radius_sq cover D hi).symm
  exact (sq_eq_sq₀ ((reference O H).metric (covers O cover) |>.metricNorm_nonneg _ _)
    ((H.metric cover).metricNorm_nonneg _ _)).mp he

theorem weight :
    (reference O H).weight (covers O cover) (equations O D) = H.weight cover D ∘ Subtype.val := by
  unfold Reference.weight
  rw [radius]
  rfl

end DivisorNeighborhoods.Shrink
