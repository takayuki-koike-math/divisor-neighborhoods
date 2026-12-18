module

public import Bridges.EdgeLocal

/-!
# Pulling a continuous Hermitian metric to a neighborhood

Pullback uses the original bundle and its total-space topology. Both
the Hermitian norm and the potential commute with restriction.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Ueda Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

open Bundle
open ANNS.HermitianMetric
open scoped Bundle
namespace Native

variable {X Z F : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {V : X → Type}
    [TopologicalSpace (TotalSpace F V)] (j : C(Z,X))

def pullSection (σ : ∀ x, V x) (x : Z) : (j *ᵖ V) x := σ (j x)

theorem section_continuous {σ : ∀ x, V x}
    (hs : Continuous (fun x => (⟨x,σ x⟩ : TotalSpace F V))) :
    Continuous (fun z => (⟨z,pullSection j σ z⟩ : TotalSpace F (j *ᵖ V))) := by
  rw [(inducing_pullbackTotalSpaceEmbedding F V j).continuous_iff]
  exact continuous_id.prodMk (hs.comp j.continuous)

theorem pair_continuous :
    Continuous (fun z : TotalSpace (F × F) ((j *ᵖ V) ×ᵇ (j *ᵖ V)) =>
      (⟨j z.proj,z.snd.1,z.snd.2⟩ : TotalSpace (F × F) (V ×ᵇ V))) := by
  have hp : Continuous (fun z : TotalSpace (F × F) ((j *ᵖ V) ×ᵇ (j *ᵖ V)) =>
      ((⟨z.proj,z.snd.1⟩ : TotalSpace F (j *ᵖ V)),
       (⟨z.proj,z.snd.2⟩ : TotalSpace F (j *ᵖ V)))) := continuous_induced_dom
  have ht := Pullback.continuous_lift F V j
  exact continuous_induced_rng.mpr ((ht.comp hp.fst).prodMk (ht.comp hp.snd))

scoped instance pullGroup [∀ y, NormedAddCommGroup (V y)] (f : Z → X) (z : Z) :
    NormedAddCommGroup ((f *ᵖ V) z) :=
  inferInstanceAs (NormedAddCommGroup (V (f z)))

variable [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]

scoped instance pullSpace (f : Z → X) (z : Z) :
    NormedSpace ℂ ((f *ᵖ V) z) :=
  inferInstanceAs (NormedSpace ℂ (V (f z)))

def metric (g : ContinuousMetric F V) : ContinuousMetric F (j *ᵖ V) where
  form z := g.form (j z)
  continuous_form := g.continuous_form.comp (pair_continuous j)

theorem pull_radius (g : ContinuousMetric F V) (σ : ∀ x, V x) :
    Metric.radius (metric j g) (pullSection j σ) id = Metric.radius g σ id ∘ j :=
  rfl

theorem pull_weight (g : ContinuousMetric F V) (σ : ∀ x, V x) :
    potential (metric j g) (pullSection j σ) = potential g σ ∘ j :=
  rfl

end Native
end DivisorNeighborhoods.Lecture
