module

public import Bridges.EdgeFourTwo
public import Bridges.BandANNS

/-!
# Smooth Hermitian metrics on the ANNS fibers

Use the original total space of the holomorphic line bundle.  The auxiliary
norm on each fiber serves only to recover its given topology.  The length
used in the estimates will always be the one defined by the Hermitian form.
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
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H 1) V)]

open ANNS.HermitianMetric
open scoped Bundle
variable (P : HolBundle.Presentation A V 1) (m : P.Metric)

namespace Native

@[instance_reducible] def group (x : X) : NormedAddCommGroup (V x) :=
  let e := P.frameEquiv (P.cover x).choose x (P.cover x).choose_spec
  NormedAddCommGroup.induced (V x) (H 1) e e.injective

@[instance_reducible] def normed (x : X) :
    letI := group P x
    NormedSpace ℂ (V x) :=
  NormedSpace.induced ℂ (V x) (H 1) (P.frameEquiv (P.cover x).choose x (P.cover x).choose_spec)

@[instance_reducible] def topology (x : X) : TopologicalSpace (V x) :=
  letI := group P x
  inferInstance

theorem topology_eq : topology P = fiberTopology V 1 := by
  funext x
  let := fiberTopology V 1
  let := P.fiberBundle
  let i := (P.cover x).choose
  have hi : x ∈ P.U i := (P.cover x).choose_spec
  let := P.linear i
  change TopologicalSpace.induced (P.read i x) _ = _
  have he : ⇑(P.read i x) = ⇑((P.e i).continuousLinearEquivAt ℂ x hi).toHomeomorph :=
    funext (P.read_apply hi)
  rw [he]
  exact ((P.e i).continuousLinearEquivAt ℂ x hi).toHomeomorph.induced_eq

theorem bundle :
    letI := group P
    letI := normed P
    ∃ b : FiberBundle (H 1) V, letI := b; VectorBundle ℂ (H 1) V := by
  let Q := fun (T : ∀ x, TopologicalSpace (V x)) =>
    letI := T
    ∃ b : FiberBundle (H 1) V, letI := b; VectorBundle ℂ (H 1) V
  change Q (topology P)
  rw [topology_eq]
  exact ⟨P.fiberBundle,P.vectorBundle⟩

@[instance_reducible] def core (x : X) : InnerProductSpace.Core ℂ (V x) where
  inner u v := m.form x v u
  conj_inner_symm u v := (m.symm x v u).symm
  add_left u v w := map_add (m.form x w) u v
  smul_left u v r := map_smulₛₗ (m.form x v) r u
  re_inner_nonneg v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (Complex.pos_iff.mp (m.pos x v hv)).1.le
  definite v hv := of_not_not fun hn => (m.pos x v hn).ne' hv

theorem continuous_inner :
    Continuous (fun z : TotalSpace (H 1 × H 1) (V ×ᵇ V) =>
      (core P m z.proj).inner z.snd.1 z.snd.2) := by
  let T := TotalSpace (H 1 × H 1) (V ×ᵇ V)
  have hj : Continuous (fun z : T => ((⟨z.proj,z.snd.1⟩ : TotalSpace (H 1) V),
      (⟨z.proj,z.snd.2⟩ : TotalSpace (H 1) V))) := continuous_induced_dom
  have hp : Continuous (fun z : T => z.proj) := P.projection.continuous.comp hj.fst
  rw [continuous_iff_continuousAt]
  intro z
  let x := z.proj
  obtain ⟨i,hi⟩ := P.cover x
  let d := P.display (A.chart x) (A.admits_chart x) (P.localFrame i)
  have hx : x ∈ d.base := ⟨A.mem x,hi⟩
  have he : ∀ᶠ y : T in 𝓝 z, y.proj ∈ d.base :=
    hp.continuousAt.eventually (d.base.isOpen.eventually_mem hx)
  have hl : ContinuousAt (fun y : T => m.lengthSq d y.proj) z := by
    apply (((m.smooth_lengthSq d).continuousOn.continuousAt
      (d.domain.isOpen.mem_nhds (d.to_domain hx))).comp
        (d.e.continuousAt (d.source hx))).comp (x := z) hp.continuousAt |>.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact congrArg (m.lengthSq d) (d.e.left_inv (d.source hy)).symm
  have hc (t : T → TotalSpace (H 1) V) (ht : Continuous t) (hz : (t z).proj = x) :
      ContinuousAt (fun y => (P.e i (t y)).2 0) z := by
    have h₀ : t z ∈ (P.e i).source := (P.e i).mem_source.mpr (hz.symm ▸ hi)
    exact (continuous_apply (0 : Fin 1)).continuousAt.comp
      (((P.e i).continuousOn.continuousAt ((P.e i).open_source.mem_nhds h₀)).comp
        (x := z) ht.continuousAt).snd
  have h₁ := hc _ hj.fst rfl
  have h₂ := hc _ hj.snd rfl
  apply ((h₂.mul h₁.star).mul (Complex.continuous_ofReal.continuousAt.comp hl)).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  change m.form y.proj y.snd.2 y.snd.1 = _
  have hy' : y.proj ∈ P.U i := d.valid hy
  rw [m.pair_line d hy]
  change ((P.localFrame i).read _ _ 0 * conj ((P.localFrame i).read _ _ 0)) * _ = _
  rw [P.read_localFrame hy',P.read_localFrame hy',P.read_apply hy',P.read_apply hy']
  rfl

def continuousMetric :
    letI := group P
    letI := normed P
    ContinuousMetric (H 1) V :=
  letI := group P
  letI := normed P
  ⟨core P m,continuous_inner P m⟩

end Native
end DivisorNeighborhoods.Lecture
