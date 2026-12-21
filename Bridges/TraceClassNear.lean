module

public import ANNS.ChapterII.FlatExtensionClass
public import ANNS.ChapterII.FlatChernNatural
public import ANNS.ChapterII.FlatChernCriterion

/-! # Restricting the Chern class to the compact support of the divisor -/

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
open OrderedCech.Comparison.Trace TopologicalComparison.SingularEdge

variable {X : TopCat.{0}} {J : Type}

/-- Identify restriction along the inclusion with the compact-trace construction
of ANNS II.3.117. No local contractibility of the subspace is used. -/
theorem pull_trace {U : J → Opens X} (hu : iSup U = ⊤)
    (Z : Set X) (hz : Z ⊆ (iSup U : Opens X)) (z : Hc (GX X ℂ) U 2) :
    globalPull (incl Z) ℂ 2 (leg (GX X ℂ).obj 2 hu z) = globalTrace Z ℂ 2 hz z := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  rw [globalPull_leg (baseChange (incl Z) U) hu (preimage_cover _ hu),
    Over.onCover_cl, globalTrace_cl]
  apply congrArg (leg (GX (TopCat.of Z) ℂ).obj 2 ((tr_cover_iff Z U).mpr hz))
  refine cl_eq_mk _ _ _ _ ?_
  funext t
  exact (traceMap_apply Z ℂ (meet U t) (a t)).symm

variable [T2Space X] [ParacompactSpace X]

/-- A degree-two class vanishing on a compact set vanishes on some open
neighborhood. The coefficients here are those of the constant sheaf. -/
theorem zero_near {Z : Set X} (hz : IsCompact Z) (w : Hs (GX X ℂ) 2)
    (h : pullConstant (incl Z) ℂ 2 w = 0) :
    ∃ N : Opens X, Z ⊆ N ∧ pullConstant (incl (N : Set X)) ℂ 2 w = 0 := by
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hz
  obtain ⟨u,rfl⟩ := (global_bijective _ 2).2 w
  obtain ⟨D,z,rfl⟩ := global_rep _ _ u
  have ht : ∀ S : Set X, S ⊆ (iSup D.family : Opens X) := by
    intro S
    rw [D.total]
    exact Set.subset_univ _
  rw [pullConstant_global, pull_trace D.total Z (ht Z)] at h
  have he : globalTrace Z ℂ 2 (ht Z) z = globalTrace Z ℂ 2 (ht Z) 0 := by
    apply (global_bijective _ 2).1
    rw [h]
    simp [globalTrace, toGlobal]
  obtain ⟨J,_,V,hV,r,s,hr⟩ := (globalTrace_eq_iff (n := 1) hz (ht Z) (ht Z) z 0).mp he
  rw [map_zero] at hr
  let N : Opens X := iSup V
  refine ⟨N,hV,?_⟩
  have hv : (N : Set X) ⊆ (iSup V : Opens X) := Set.Subset.rfl
  rw [pullConstant_global, pull_trace D.total _ (ht N), ← globalTrace_refine (ht N) hv r, hr]
  have he' : globalTrace (N : Set X) ℂ 2 hv (0 : Hc (GX X ℂ) V 2) = 0 := by
    simp [globalTrace, toGlobal]
    exact map_zero _
  exact (congrArg (globalMap (GX (TopCat.of (N : Set X)) ℂ) 2) he').trans (map_zero _)

end DivisorNeighborhoods.Trace.RealClass
