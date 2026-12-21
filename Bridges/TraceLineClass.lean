module

public import Bridges.TraceSmoothFlat
public import Bridges.TraceClassNear
public import Bridges.TraceRealClass

/-! # The restricted line in the continuous atlases of ANNS II -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterII ANNS.AlgebraicTopology
open CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas BaseMap
attribute [local instance] OrderedCech.has_ext

namespace DivisorNeighborhoods.Trace.RealClass
open ANNS.ChapterIII ComplexTangent Set Filter
open scoped Topology Manifold ContDiff Classical
variable {n : ℕ} {X J : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {U : J → Set X} (L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U)
    (cover : ∀ x, ∃ i, x ∈ U i)

/-- The same transitions as those used to compute curvature. Values outside
the double intersection will not enter the cohomology class. -/
def continuousLine : Cocycle J X ℂˣ where
  U := U
  isOpen_U := L.isOpen
  cover := cover
  transition i j x := if h : x ∈ U i ∩ U j then Units.mk0 _ (L.ne i j x h) else 1
  continuousOn_transition i j := by
    apply Units.isEmbedding_val₀.continuousOn_iff.mpr
    apply (L.hol i j).continuousOn.congr
    intro x hx
    simp only [Function.comp_apply, dite_eq_left hx, Units.val_mk0]
  cocycle i j k x hi hj hk := by
    apply Units.ext
    simp only [Units.val_mul, dite_eq_left (show x ∈ U i ∩ U j from ⟨hi,hj⟩),
      dite_eq_left (show x ∈ U j ∩ U k from ⟨hj,hk⟩), dite_eq_left (show x ∈ U i ∩ U k from ⟨hi,hk⟩),
      Units.val_mk0]
    exact L.law i j k x ⟨⟨hi,hj⟩,hk⟩

/-- Pull back along the actual subspace inclusion, including for singular Y. -/
def onSet (Y : Set X) : Cocycle J Y ℂˣ :=
  (continuousLine L cover).pullback (Comparison.Trace.incl (X := TopCat.of X) Y).hom

theorem onSet_eq (Y : Set X) (i j : J) (x : Y) (hi : x.val ∈ U i) (hj : x.val ∈ U j) :
    ((onSet L cover Y).transition i j x).val = L.g i j x.val := by
  change ((continuousLine L cover).transition i j x.val).val = _
  simp only [continuousLine, dite_eq_left (show x.val ∈ U i ∩ U j from ⟨hi,hj⟩), Units.val_mk0]

end DivisorNeighborhoods.Trace.RealClass
