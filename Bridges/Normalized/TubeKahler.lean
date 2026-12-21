module

public import Bridges.Normalized.LocalKahler
public import Bridges.Normalized.TubeLevi
public import Bridges.Normalized.StripPotential

/-!
# The Kähler form at the end of §3

We use the flat form on the square elliptic curve with local potential
`‖a‖ ^ 2`. The potential for its pullback plus the transverse term
is `‖a‖ ^ 2 + rho` in the strip coordinates.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600
attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

open Kahler StripPotential

private theorem normalized_neighborhood {z : Circle} {A : Atlas (Fiber z)} {k : A.Pure 2}
    (hw : A.Regular charts.atlas (inclusion.total z))
    (hi : Immersive k charts.pure (inclusion.total z)) :
    letI := k.charted
    letI := k.complex ∞
    ∃ V : TopologicalSpace.Opens (Fiber z), tubes.curve z ⊆ V ∧
      ∀ W : TopologicalSpace.Opens (Fiber z), W ≤ V →
        ∃ g : Kahler.Background (H 2) W, g.IsKahler ∧
          ∀ i (x : W), x.val ∈ region z i → g.coeff x x = levi (H 2) (potential z i) x.val := by
  let := k.charted
  let := k.complex ∞
  refine kahler_of_local_potentials (region z) (potential z) (opened z) (StripPotential.covers z) ?_ ?_ ?_
  · intro i x h
    obtain ⟨ha,hw',_⟩ := coordinates hw hi h
    exact Coordinates.smooth_pull (TubeLevi.potential_smooth (unitParam z) ha hw' (local_radius h))
  · intro i j x h h'
    obtain ⟨ha,hw',_⟩ := coordinates hw hi h
    have hb := (coordinates hw hi h').1
    obtain ⟨c,hc⟩ := displacement h h' ha.continuousAt hb.continuousAt
    exact TubeLevi.overlap ha hb (TubeLevi.radius_smooth (unitParam z) ha hw' (local_radius h)) hc
  · intro i x h hx
    obtain ⟨ha,hw',hi'⟩ := coordinates hw hi h
    exact (TubeLevi.potential_positive (unitParam z) ha hw' (local_radius h) ((equation h).mp hx) hi').pos

/-- Restore the factor in the displayed form at the end of §3.
The project's `ddc` includes a factor of `1 / (2 * π)`. -/
private theorem unnormalize {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    {g : Kahler.Background (H 2) X} (h : g.IsKahler) :
    ∃ k : Kahler.Background (H 2) X, k.IsKahler ∧
      ∀ x, k.coeff x x = (2 * Real.pi) • g.coeff x x := by
  let r := 2 * Real.pi
  have hr : 0 < r := by unfold r; positivity
  let k : Kahler.Background (H 2) X :=
    { coeff := fun x y => r • g.coeff x y
      pos := by
        intro x
        refine ⟨⟨fun v w => ?_,fun v w => ?_⟩,fun v hv => ?_⟩
        · change (r • g.coeff x x ![v,w]).im = 0
          simp [Complex.real_smul,(g.pos x).real]
        · exact congrArg (r • ·) ((g.pos x).invariant v w)
        · change 0 < (r • g.coeff x x ![v,Complex.I • v]).re
          simpa [Complex.real_smul,Coefficients.thetaEntry] using mul_pos hr ((g.pos x).pos v hv)
      cont := fun x => (g.cont x).const_smul r
      transport := fun x y hx => congrArg (r • ·) (g.transport x y hx) }
  refine ⟨k,⟨fun x => (contDiffAt_const (c := r)).smul (h.smooth x),fun x => ?_⟩,fun x => rfl⟩
  change extDeriv (r • (g.coeff x ∘ (chartAt (H 2) x).symm)) (chartAt (H 2) x x) = 0
  rw [extDeriv_smul,h.closed,smul_zero]

/-- The form of §3 with the paper's normalization of `i ∂∂̄`. -/
def stripForm {z : Circle} [ChartedSpace (H 2) (Fiber z)] (i : Total) (x : Fiber z) :=
  Connection.iTheta (localFn (H 2) (StripPotential.potential z i) x) (chartAt (H 2) x x)

/-- The form on small open sets, expressed in each lift of the elliptic coordinate. -/
theorem kahler_neighborhood {z : Circle} {A : Atlas (Fiber z)} {k : A.Pure 2}
    (hw : A.Regular charts.atlas (inclusion.total z))
    (hi : Immersive k charts.pure (inclusion.total z)) :
    letI := k.charted
    letI := k.complex ∞
    ∃ V : TopologicalSpace.Opens (Fiber z), tubes.curve z ⊆ V ∧
      ∀ W : TopologicalSpace.Opens (Fiber z), W ≤ V →
        ∃ g : Kahler.Background (H 2) W, g.IsKahler ∧
          ∀ i (x : W), x.val ∈ region z i → g.coeff x x = stripForm i x.val := by
  let := k.charted
  let := k.complex ∞
  obtain ⟨V,hV,hg⟩ := normalized_neighborhood hw hi
  refine ⟨V,hV,fun W hW => ?_⟩
  obtain ⟨g,hk,he⟩ := hg W hW
  obtain ⟨g',hk',he'⟩ := unnormalize hk
  refine ⟨g',hk',fun i x hx => ?_⟩
  rw [he',he i x hx,levi,Connection.ddc,smul_inv_smul₀ (by positivity : 2 * Real.pi ≠ 0)]
  rfl

end DivisorNeighborhoods.Gamma.Family.Tubes
