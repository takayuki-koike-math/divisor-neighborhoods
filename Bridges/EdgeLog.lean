module

public import Bridges.EdgeRadius
public import Bridges.LectureIdentity
public import Bridges.LectureVolume

/-!
# The weight of the canonical section

Use the actual Chern form and the norm of the global canonical section
of the Cartier line. The equality off the support holds in the ANNS
exterior algebra, before wedging with any power of the background form.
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

open Exterior Coefficients
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D)

variable (h : A.Pure n) (m : (line A D).data.Metric)

theorem log_reference :
    letI := h.charted
    letI := h.complex ∞
    logNorm F.effective m =
      ((F.lineCharts h).reference m).weight F.cover (F.frames.equations h) := by
  let := h.charted
  let := h.complex ∞
  unfold logNorm
  rw [F.section_radius_reference h m]
  rfl

theorem log_metric :
    letI := h.charted
    letI := h.complex ∞
    ∀ R : Reference (F.frames.bundle h),
      logNorm F.effective ((F.lineCharts h).metric R) = R.weight F.cover (F.frames.equations h) := by
  let := h.charted
  let := h.complex ∞
  intro R
  unfold logNorm
  rw [F.section_radius h R]
  rfl

theorem weight_regular (hd : Weil.Effective D) {x : X} (hx : x ∉ supportOf A D) :
    letI := h.charted
    SmoothAt (H n) (logNorm hd m) x := by
  let := h.charted
  let := h.complex ∞
  let G := choose A hd
  rw [show logNorm hd m = _ from G.log_reference h m]
  exact Reference.weight_smooth _ _ _ hx

theorem chern_log (hd : Weil.Effective D) {x : X} (hx : x ∉ supportOf A D) :
    letI := h.charted
    realize11 (chernAt h m x) = levi (H n) (logNorm hd m) x := by
  let := h.charted
  let := h.complex ∞
  let G := choose A hd
  rw [show logNorm hd m = _ from G.log_reference h m]
  exact ((G.lineCharts h).read_reference m x).trans (Reference.curvature_off _ _ _ hx)

theorem chern_weight (hd : Weil.Effective D) {x : X} (hx : x ∉ supportOf A D) :
    letI := h.charted
    chernAt h m x = ddcu n (logNorm hd m) x := by
  let := h.charted
  have hs := weight_regular h m hd hx
  have hc := chernAt_type h m x
  have hw : ofType 1 1 (ddcu n (logNorm hd m) x) := ofType_iff.mpr (complexLevi_mem _ _)
  have hh := ofType_iff.mpr (Submodule.sub_mem _ (ofType_iff.mp hc) (ofType_iff.mp hw))
  apply sub_eq_zero.mp
  apply (realize11_zero_iff hh).mp
  apply put_injective
  rw [← realize_type11 hh,map_sub,realize_type11 hc,chern_log h m hd hx,ddcu,
    realize_ddc hs.two,map_zero]
  exact sub_self _

/-- The local equation is allowed to have an arbitrary multiple zero.
The metric is the genuine ANNS metric, not a list of scalar functions. -/
def chernBound (h : A.Pure n) (m : (line A D).data.Metric) (x : X)
    (A₀ : OneOne.Mat n) (b : ℝ) : Prop :=
  ∀ v : H n, |thetaEntry (realize11 (chernAt h m x)) v| ≤ b * OneOne.g A₀ v v

/-- The chosen background and both metrics are given in ANNS. -/
def smallChern (h : A.Pure n) (hd : Weil.Effective D) (a : Fundamental.Metric h)
    (m₀ m : (line A D).data.Metric) (μ : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝ˢ (supportOf A D),
    chernBound h m x (a.val x) (B * sectionRadius hd m₀ x ^ (2 * μ))

end WeilFrames
end DivisorNeighborhoods.Lecture
