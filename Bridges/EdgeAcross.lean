module

public import Bridges.EdgeSection

/-!
# The curvature estimate on a full neighborhood

Pass from a punctured estimate to the same inequality at every point of
the support. The test vectors are transported to a fixed holomorphic
chart before taking the limit.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Kahler Ueda
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y U : Set M} {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) {μ : ℕ}

open Coefficients Exterior
namespace Reference

omit [FiniteDimensional ℝ E] in
theorem curvature_bound_at (k : Background E M) (D : Equations Y L)
    (H₀ Hμ : Reference L) {B : ℝ}
    (hb : ∀ᶠ x in punctured Y, ∀ v : E,
      |thetaEntry (levi E (Hμ.weight cover D) x) v| ≤
        B * H₀.radius cover D x ^ (2 * μ) * thetaEntry (k.coeff x x) v)
    {y : M} (hy : y ∈ Y) (v : E) :
    |thetaEntry (Hμ.curvature cover y) v| ≤
      B * H₀.radius cover D y ^ (2 * μ) * thetaEntry (k.coeff y y) v := by
  obtain ⟨i,hi⟩ := cover y
  let e := chartAt E y
  let a := Hμ.frameWeight i
  let T := fun x => Connection.ddc (localFn E a y) (e x)
  let r := fun x => H₀.r i x * ‖D.w i x‖ ^ 2
  have hr : ContinuousAt r y :=
    ((H₀.smooth i).contMDiffAt ((L.isOpen i).mem_nhds hi)).continuousAt.mul
      (((D.hol i).contMDiffAt ((L.isOpen i).mem_nhds hi)).continuousAt.norm.pow 2)
  have ht : ContinuousAt T y :=
    (Gluing.smooth_ddc (Hμ.frameWeight_smooth hi)).1.continuousAt.comp
      (e.continuousAt (mem_chart_source E y))
  have hv' (q : M → Piece E 2) (hq : ContinuousAt q y) :
      ContinuousAt (fun x => thetaEntry (q x) v) y :=
    Complex.continuous_re.continuousAt.comp
      (hq.eval (g := fun _ => ![v,Complex.I • v]) continuousAt_const)
  rw [Hμ.curvature_frame cover hi,pow_mul,H₀.radius_sq cover D hi]
  by_contra! hc
  have hu : ∀ᶠ x in 𝓝 y,
      B * r x ^ μ * thetaEntry (k.coeff y x) v < |thetaEntry (T x) v| :=
    ((continuousAt_const.mul (hr.pow μ)).mul (hv' _ (k.cont y))).eventually_lt (hv' T ht).abs hc
  rw [punctured,eventually_inf_principal,eventually_nhdsSet_iff_forall] at hb
  apply D.nonzero i y hi hy
  filter_upwards [hu,hb y hy,(L.isOpen i).eventually_mem hi,
    e.open_source.eventually_mem (mem_chart_source E y)] with x hx hbx hxi hxe
  rw [← D.support i x hxi]
  by_contra hn
  obtain ⟨w,hw⟩ := change_surjective hxe v
  have hh := hbx hn w
  have hg : levi E (Hμ.weight cover D) x =
      (T x).compContinuousLinearMap (Kahler.change E x y) := by
    rw [← Hμ.curvature_off cover D hn,Hμ.curvature_frame cover hxi]
    exact (Hμ.frameWeight_smooth hxi).levi_change hxe
  rw [Background.line_transport hxe _ _ hg,Background.line_transport hxe _ _ (k.transport x y hxe),
    hw,pow_mul,H₀.radius_sq cover D hxi] at hh
  exact hx.not_ge hh

/-- The estimate stated directly on the curvature of the line metric, even
at zeros of the canonical section. -/
def smallCurvature (k : Background E M) (H : Reference L) (Y : Set M)
    (r : M → ℝ) (μ : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝ˢ Y, ∀ v : E,
    |thetaEntry (H.curvature cover x) v| ≤ B * r x ^ (2 * μ) * thetaEntry (k.coeff x x) v

omit [FiniteDimensional ℝ E] in
theorem small_iff_lines (k : Background E M) (D : Equations Y L) (H₀ Hμ : Reference L) :
    Hμ.smallCurvature cover k Y (H₀.radius cover D) μ ↔
    lineBound k Y (Hμ.weight cover D) (H₀.radius cover D) μ := by
  constructor
  · rintro ⟨B,hB,hb⟩
    refine ⟨B,hB,?_⟩
    rw [punctured,eventually_inf_principal]
    filter_upwards [hb] with x hx hn
    rwa [← Hμ.curvature_off cover D hn]
  · rintro ⟨B,hB,hb⟩
    have hh := fun {x} (hx : x ∈ Y) => curvature_bound_at cover k D H₀ Hμ hb hx
    rw [punctured,eventually_inf_principal] at hb
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with x hx
    by_cases hn : x ∈ Y
    · exact hh hn
    · rw [Hμ.curvature_off cover D hn]
      exact hx hn

/-- The full estimate (4.5) with no assumptions beyond curvature. -/
theorem estimates_iff_curvature (k : Background E M) (D : Equations Y L)
    (H₀ Hμ : Reference L) (hY : IsCompact Y) :
    Estimates45 k Y (Hμ.weight cover D) (H₀.radius cover D) μ ↔
    Hμ.smallCurvature cover k Y (H₀.radius cover D) μ :=
  (estimates_iff_lines cover k D H₀ Hμ hY).trans (small_iff_lines cover k D H₀ Hμ).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem curvature_zero (k : Background E M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hs : Hμ.smallCurvature cover k Y (H₀.radius cover D) μ) (hμ : 0 < μ)
    {x : M} (hx : x ∈ Y) : Hμ.curvature cover x = 0 ∧ Hμ.curvatureForm cover x = 0 := by
  obtain ⟨B,_,hb⟩ := hs
  obtain ⟨i,hi⟩ := cover x
  have hr : H₀.radius cover D x ^ (2 * μ) = 0 := by
    rw [pow_mul,H₀.radius_sq cover D hi,(D.support i x hi).mp hx,norm_zero,
      zero_pow (by decide : 2 ≠ (0 : ℕ)),mul_zero,zero_pow hμ.ne']
  have he := (eventually_nhdsSet_iff_forall.mp hb x hx).self_of_nhds
  rw [hr,mul_zero] at he
  have hz : Hμ.curvature cover x = 0 := by
    apply ext₂
    intro v w
    have hu := (Hμ.curvature_real cover x).mixed_estimate (k.pos x).toReal11 he v w
    rw [zero_mul] at hu
    exact norm_le_zero_iff.mp hu
  refine ⟨hz,?_⟩
  rw [curvatureForm,hz]
  rfl

end Reference
end DivisorNeighborhoods
