module

public import ANNS.ChapterIII.DivisorGlobalLog
public import Bridges.LectureDivisor
public import Bridges.EdgeConnection

/-!
# The ANNS divisor metric in the local equations of Theorem 1.1

Use the actual local Weil equations to choose frames of the divisor
bundle. Their squared norms satisfy the transition rule throughout each
overlap, including on the support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface

open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open DivisorMetric Cartier.Twist LocalEquation Fractions
open TopologicalSpace Set Filter Lecture
open scoped Topology Manifold ContDiff nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5400

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {D : Weil.Divisor A.object}
    (a : A.Pure 2) (F : WeilFrames A D) (g : (divisorBundle D).data.Metric)

def equation (i : X) : Equation (Cartier.ofWeil A.manifold D) :=
  ⟨F.base i,liftUnit (F.localEq i).regular,
    (Principal.equation_iff A.manifold D _).mp (F.localEq i).divisor⟩

def divisorDisplay (i : X) {c : OpenPartialHomeomorph X (H 2)}
    (hc : A.Admits ⟨2,c⟩) : (divisorBundle D).data.Display :=
  (divisorBundle D).data.display ⟨2,c⟩ hc ((divisorBundle D).data.localFrame (equation F i))

private theorem transition_eq (i j : X) :
    Eqn.change (equation F i).defines (equation F j).defines inf_le_left inf_le_right =
      (F.localEq i).ratio (F.localEq j) :=
  ((F.localEq i).ratio_exists (F.localEq j)).unique
    (Eqn.ratio (equation F i).defines (equation F j).defines inf_le_left inf_le_right)
    ((F.localEq i).ratio_exists (F.localEq j)).exists.choose_spec

theorem coefficient_eq (i j : X) {c : OpenPartialHomeomorph X (H 2)}
    (hc : A.Admits ⟨2,c⟩) {x : X} (hx : x ∈ F.frames.W i ∩ F.frames.W j) :
    (divisorDisplay F i hc).coefficient (divisorDisplay F j hc) 0 0 x = F.frames.g i j x := by
  let P := (divisorBundle D).data
  change (P.localFrame (equation F i)).read x
    ((P.localFrame (equation F j)).write x (Pi.single 0 1)) 0 = _
  rw [P.read_localFrame (i := equation F i) hx.1,P.write_localFrame (i := equation F j) hx.2]
  let y : ↥(F.base i ⊓ F.base j) := ⟨x,hx⟩
  have e := basis_read (equation F i) (equation F j) inf_le_left inf_le_right y
  rw [transition_eq F i j] at e
  exact e.trans ((Atlas.value (A := A) (W := F.base i ⊓ F.base j)
    ((F.localEq i).ratio (F.localEq j)).val y).trans (Atlas.extend_eq (F.frames.ratio i j).val y).symm)

def normSq (i x : X) : ℝ := g.lengthSq (divisorDisplay F i (a.admitted x)) x

theorem normSq_eq (i : X) {c : OpenPartialHomeomorph X (H 2)} (hc : A.Admits ⟨2,c⟩) :
    normSq a F g i = g.lengthSq (divisorDisplay F i hc) := rfl

theorem normSq_smooth (i : X) :
    letI := a.charted
    ContMDiffOn 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (normSq a F g i) (F.frames.W i) := by
  let := a.charted
  intro x hx
  let d := divisorDisplay F i (a.admitted x)
  have h : x ∈ d.base := ⟨a.mem x,hx⟩
  have hs := (g.smooth_lengthSq d).contDiffAt (d.domain.isOpen.mem_nhds (d.to_domain h))
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  refine ⟨?_,hs.contDiffWithinAt⟩
  apply (hs.continuousAt.comp (d.e.continuousAt (d.source h))).congr
  filter_upwards [d.e.open_source.eventually_mem (d.source h)] with y hy
  exact congrArg (g.lengthSq d) (d.e.left_inv hy)

def reference :
    letI := a.charted
    Reference (F.frames.bundle a) :=
  letI := a.charted
  { r := normSq a F g
    pos := fun i x hx => g.lengthSq_pos (divisorDisplay F i (a.admitted x)) ⟨a.mem x,hx⟩
    smooth := normSq_smooth a F g
    change := by
      intro i j x hx
      have hi : x ∈ (divisorDisplay F i (a.admitted x)).base := ⟨a.mem x,hx.1⟩
      have e := g.lengthSq_change (divisorDisplay F i (a.admitted x))
        (divisorDisplay F j (a.admitted x)) hi
      rw [coefficient_eq F i j _ hx,mul_comm] at e
      exact e }

theorem reference_weight (i : X) {c : OpenPartialHomeomorph X (H 2)} (hc : A.Admits ⟨2,c⟩) :
    letI := a.charted
    (reference a F g).frameWeight i = g.weight (divisorDisplay F i hc) := rfl

end DivisorNeighborhoods.Trace.Surface
