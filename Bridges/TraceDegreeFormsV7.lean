module

public import Bridges.TraceOpenVolumeV7

/-!
# Restriction of differential forms in the integral model of Theorem 1.1

The original and restricted point frames can choose different chart
indices. In any common real chart their pullbacks agree on its restricted
target. Thus the local derivative graphs restrict along with the forms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.OnOpen
open Set Filter Kahler Exterior
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

open ANNS.OrientedAtlasIntegral ANNS.ChapterIII ComplexTangent
local notation "Box" => ANNS.BoxFormStokes.Model
attribute [local instance] complexCharts complexStructure

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] {Ω : TopologicalSpace.Opens X} (hΩ : Nonempty Ω)
    {r : ℕ} {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X)) [ChartedSpace (Box r) X]
    (C : OrientedCover c)

theorem restrict_coord (a : X → Total (H n)) (i : I) {y : Box r}
    (hy : y ∈ (realCharts hΩ c i).target) :
    ((restrict_domain hΩ N).frames (oriented hΩ C)).coord
      (realCharts hΩ c i) (fun x => a x.val) y =
      (N.frames C).coord (c i) a y := by
  change pull _ (a ((realCharts hΩ c i).symm y).val) = pull _ (a ((c i).symm y))
  rw [(restrict_domain hΩ N).tangent (oriented hΩ C) i hy, N.tangent C i hy.1]
  simp only [id_eq]
  rw [(patch_germ n hΩ i hy).fderiv_eq,real_inverse hΩ i hy]

variable {a b u v : X → Total (H n)}

theorem restrict_derivative (ha : (N.frames C).Derivative c a b) :
    ((restrict_domain hΩ N).frames (oriented hΩ C)).Derivative (realCharts hΩ c)
      (fun x => a x.val) (fun x => b x.val) := by
  intro i y hy
  rw [restrict_coord hΩ N C b i hy]
  apply (ha i y hy.1).localize
  filter_upwards [(realCharts hΩ c i).open_target.eventually_mem hy] with z hz
  exact (restrict_coord hΩ N C a i hz).symm

private theorem restrict_conjugate (ha : ((N.frames C).pair C).c.graph a b) :
    (((restrict_domain hΩ N).frames (oriented hΩ C)).pair (oriented hΩ C)).c.graph
      (fun x => a x.val) (fun x => b x.val) :=
  restrict_derivative hΩ N C (a := turn X (H n) a) (b := scale • turn X (H n) b) ha

private theorem restrict_step (ha : ((N.frames C).pair C).Step a u v) :
    (((restrict_domain hΩ N).frames (oriented hΩ C)).pair (oriented hΩ C)).Step
      (fun x => a x.val) (fun x => u x.val) (fun x => v x.val) :=
  ⟨restrict_derivative hΩ N C ha.dx, restrict_conjugate hΩ N C ha.cy,
    restrict_derivative hΩ N C ha.ex', restrict_conjugate hΩ N C ha.ey'⟩

/-- The four witnesses for the derivative identities all restrict pointwise. -/
theorem restrict_forms (ha : a ∈ ((N.frames C).pair C).forms) :
    (fun x : Ω => a x.val) ∈
      (((restrict_domain hΩ N).frames (oriented hΩ C)).pair (oriented hΩ C)).forms := by
  obtain ⟨s,t,z,h⟩ : ∃ s t z, ((N.frames C).pair C).Closed a s t z := ha
  exact ⟨fun x => s x.val,fun x => t x.val,fun x => z x.val,
    restrict_step hΩ N C h.main, restrict_step hΩ N C h.first,
    restrict_step hΩ N C h.second, restrict_step hΩ N C h.mixed⟩

/-- A form in the restricted model with exactly the ambient point values. -/
def restrictForm (a : ((N.frames C).pair C).forms) :
    (((restrict_domain hΩ N).frames (oriented hΩ C)).pair (oriented hΩ C)).forms :=
  ⟨fun x => a.val x.val,restrict_forms hΩ N C a.property⟩

/-- The exterior derivative in the restricted model has the ambient coefficients. -/
theorem restrictForm_d (a : ((N.frames C).pair C).forms) (x : Ω) :
    ((((restrict_domain hΩ N).frames (oriented hΩ C)).pair (oriented hΩ C)).calculus.d
      (restrictForm hΩ N C a)).val x = (((N.frames C).pair C).calculus.d a).val x.val :=
  congrFun (Forms.Pair.read_d _ (a := restrictForm hΩ N C a)
    (restrict_derivative hΩ N C (((N.frames C).pair C).d_spec a))) x

end DivisorNeighborhoods.Trace.OnOpen
