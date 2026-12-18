module

public import Bridges.CanonHermitian
public import Bridges.OpenMetric

/-!
# Intrinsic estimates on an open Hermitian neighborhood

Transfer both operator estimates to ANNS coordinates with the metric
of the neighborhood. The unit ball here is the actual real unit ball.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open Filter Set Kahler
open scoped Topology Manifold ContDiff ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterIII ComplexTangent ComplexGeometry Atlas Atlas.Pure
open ANNS.ManifoldExteriorDerivative
open Bidegree Fundamental
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (h : A.Pure n) {O : TopologicalSpace.Opens X}


variable (a : Metric (Atlas.open_pure h O))


theorem open_operator (x : O) (ψ : O → ℝ) (B C : ℝ) :
    letI := h.charted
    SmoothAt (H n) ψ x →
      (boundsAt a ψ x B C ↔ operatorBounds (openBackground h a) ψ x x B C) := by
  let := h.charted
  intro hs
  let f := ψ ∘ ((Atlas.open_pure h O).coord x).symm
  let z := chartAt (H n) x x
  have he : localFn (H n) ψ x =ᶠ[𝓝 z] f := open_localFn h x ψ
  have he' : (Atlas.open_pure h O).coord x x = z := open_coord h x x
  have hf : ContDiffAt ℝ 2 f z := hs.two.congr_of_eventuallyEq he.symm
  have hd (v w : H n) : ‖levi (H n) ψ x ![v,w]‖ = |Cartesian.ddc f z v w| := by
    rw [levi,Connection.ddc_congr he,ddc_agrees hf,Complex.norm_real,Real.norm_eq_abs]
  have ht (v : H n) : ‖diff (H n) ψ x v‖ ^ 2 = |fderiv ℝ f z v| ^ 2 := by
    rw [diff,he.fderiv_eq,Real.norm_eq_abs]
  have hu := fun v => open_unit_ball h a x v
  unfold boundsAt
  rw [he']
  constructor
  · rintro ⟨hg,hw⟩
    constructor
    · intro v hv
      exact (ht v).trans_le (hg v ((hu v).mp hv))
    · intro v hv
      have hv' : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
      change ‖levi (H n) ψ x v‖ ≤ C
      rw [hv',hd]
      exact hw _ _ ((hu _).mp (hv 0)) ((hu _).mp (hv 1))
  rintro ⟨hg,hw⟩
  refine ⟨fun v hv => (ht v).symm.trans_le (hg v ((hu v).mpr hv)),?_⟩
  intro v w hv hw'
  apply (hd v w).symm.trans_le
  apply hw
  intro i
  fin_cases i
  · exact (hu _).mpr hv
  · exact (hu _).mpr hw'

theorem open_estimates {Y : Set O} {ψ r : O → ℝ} {μ : ℕ} :
    letI := h.charted
    (∀ x ∉ Y, SmoothAt (H n) ψ x) →
      (estimates a Y ψ r μ ↔ Estimates45 (openBackground h a) Y ψ r μ) := by
  let := h.charted
  intro hs
  have hn := eventually_punctured isOpen_univ (subset_univ Y)
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => eventually_congr (hn.mono fun x hx =>
      and_congr_right fun _ => and_congr_right fun _ =>
        open_operator h a x ψ _ _ (hs x hx.2))

end DivisorNeighborhoods.Lecture
