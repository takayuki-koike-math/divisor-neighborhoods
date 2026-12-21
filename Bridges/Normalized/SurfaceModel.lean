module

public import Bridges.GammaSuspensionV7

/-!
# Surface coordinates for Lemma 3.1

The suspension uses functions on `Fin 2` as coordinates. ANNS Chapter V
uses pairs. Transport each preferred chart by the same complex linear
equivalence, keeping the underlying points and open sets unchanged.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.SurfaceModel
open ANNS.ChapterIII ComplexTangent
open Set Filter
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

def e : H 2 ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.piFinTwo ℂ (fun _ => ℂ)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]

def coord (x : X) : OpenPartialHomeomorph X (ℂ × ℂ) :=
  (chartAt (H 2) x).transHomeomorph e.toHomeomorph

@[instance_reducible] def paired (X : Type) [TopologicalSpace X] [ChartedSpace (H 2) X] :
    ChartedSpace (ℂ × ℂ) X where
  atlas := range coord
  chartAt := coord
  mem_chart_source := fun x => mem_chart_source (H 2) x
  chart_mem_atlas := fun x => mem_range_self x

attribute [local instance] paired

theorem manifold [IsManifold 𝓘(ℂ,H 2) ∞ X] : IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X := by
  have hf (y : X) : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) ∞ (coord y) (coord y).source :=
    e.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have hi (x : X) : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,H 2) ∞ (coord x).symm (coord x).target :=
    contMDiffOn_chart_symm.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ h => h)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have h := (hf y).comp ((hi x).mono inter_subset_left) (fun _ h => h.2)
  exact (h.contDiffOn z hz.1).mono inter_subset_left

theorem toPair (x : X) : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ,ℂ × ℂ) ∞ (id : X → X) x := by
  let c := chartAt (H 2) x
  apply contMDiffAt_iff.mpr
  refine ⟨continuousAt_id,?_⟩
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source (H 2) x))] with z hz
  exact congrArg e (c.right_inv hz)

theorem ofPair (x : X) : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,H 2) ∞ (id : X → X) x := by
  let c := chartAt (H 2) x
  apply contMDiffAt_iff.mpr
  refine ⟨continuousAt_id,?_⟩
  apply ContDiffAt.contDiffWithinAt
  apply e.symm.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(coord x).open_target.mem_nhds
    ((coord x).map_source (mem_chart_source (H 2) x))] with z hz
  exact c.right_inv (show e.symm z ∈ c.target from hz)

theorem toPairReal (x : X) : ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ × ℂ) ∞ (id : X → X) x :=
  contMDiffAt_iff.mpr ⟨continuousAt_id,(contMDiffAt_iff.mp (toPair x)).2.restrict_scalars ℝ⟩

end DivisorNeighborhoods.Gamma.SurfaceModel
