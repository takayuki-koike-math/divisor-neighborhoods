module

public import Bridges.Normalized.SuspensionType

/-!
# A finite smooth partition along the compact curve

Take bump functions centered on the curve with support in the chosen
coordinate patches. Compactness gives a finite family of plateaus
covering the curve, so no countability assumption on the surface is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent Set Filter
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem partition {X J : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℝ,H 2) ∞ X] [T2Space X] {C : Set X} (hc : IsCompact C)
    (V : J → Set X) (ho : ∀ j, IsOpen (V j)) (hcov : C ⊆ ⋃ j, V j) :
    ∃ (K : Type) (_ : Fintype K) (i : K → J) (ρ : SmoothPartitionOfUnity K 𝓘(ℝ,H 2) X C),
      ρ.IsSubordinate (fun l => V (i l)) := by
  classical
  choose j hj using fun b : C => mem_iUnion.mp (hcov b.property)
  have hB (b : C) : ∃ f : SmoothBumpFunction 𝓘(ℝ,H 2) b.val, tsupport f ⊆ V (j b) := by
    have hv := (ho (j b)).mem_nhds (hj b)
    obtain ⟨f,hf,_⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ,H 2)) hv).mem_iff.mp hv
    exact ⟨f,hf⟩
  choose f hf using hB
  let U (b : C) := interior {x | f b x = 1}
  have hU : C ⊆ ⋃ b, U b := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (f ⟨x,hx⟩).eventuallyEq_one⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior) hU
  let B : SmoothBumpCovering ↥s 𝓘(ℝ,H 2) X C := {
    c := fun l => l.val.val
    toFun := fun l => f l.val
    c_mem' := fun l => l.val.property
    locallyFinite' := locallyFinite_of_finite _
    eventuallyEq_one' := by
      intro x hx
      obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp (hs hx)
      exact ⟨⟨b,hb⟩,mem_interior_iff_mem_nhds.mp hx⟩ }
  refine ⟨↥s,inferInstance,fun l => j l.val,B.toSmoothPartitionOfUnity,?_⟩
  intro l
  exact (closure_mono (B.support_toSmoothPartitionOfUnity_subset l)).trans (hf l.val)

end DivisorNeighborhoods.Gamma.Tube
