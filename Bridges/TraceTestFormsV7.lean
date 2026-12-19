module

public import Bridges.TraceTensorProofV7

/-!
# Local integration by parts with the two closed forms of §2
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

open Coefficients Forms
variable {n : ℕ}

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [ChartedSpace (H n) Y] [IsManifold 𝓘(ℂ,H n) ∞ Y] {κ : Kahler.Form (H n) Y}
    (R : Reader κ) {ν : Measure Y}

def hess (f : Y → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) : forms n Y :=
  ⟨levi (H n) f, levi_mem hf⟩

/-- A test direction in the measurable tensor coordinates. Its adjoint
on a scalar test g is a continuous density supported in tsupport g. -/
structure TestDirection (ν : Measure Y) (p : Y → Fiber n) : Prop where
  meas : Measurable p
  bound : ∃ b : Y → ℝ, Continuous b ∧ ∀ y, ‖p y‖ ≤ b y
  transfer : ∀ g : Y → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g → HasCompactSupport g →
    ∃ b : Y → ℝ, Continuous b ∧ tsupport b ⊆ tsupport g ∧
      ∀ (f : Y → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f),
        (∫ y, g y * ⟪R.value (hess f hf) y,p y⟫_ℝ ∂ν) = ∫ y, f y * b y ∂ν

def unitTrace (n : ℕ) : Fiber n := (InnerProductSpace.toDual ℝ (Fiber n)).symm contract

theorem unitTrace_inner (v : Fiber n) : ⟪v,unitTrace n⟫_ℝ = contract v := by
  rw [real_inner_comm,unitTrace,InnerProductSpace.toDual_symm_apply]

def traceDirection (n : ℕ) := ((n-1).factorial : ℝ) • unitTrace n

def mixedDirection (v : Fiber n) :=
  ((n-2).factorial : ℝ) • (contract v • unitTrace n - v)

theorem mixedDirection_inner (u v : Fiber n) :
    ⟪u,mixedDirection v⟫_ℝ =
      ((n-2).factorial : ℝ) * (contract u * contract v - ⟪v,u⟫_ℝ) := by
  rw [mixedDirection,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    unitTrace_inner,real_inner_comm u v,mul_comm (contract v)]

variable [T2Space Y] [SigmaCompactSpace Y] [IsFiniteMeasure ν]
variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Y]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Y]
    {I : Type} {c : I → OpenPartialHomeomorph Y (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    (m : Kahler.Model C (id : Y → Y) ν κ.toBackground (LinearEquiv.refl ℂ (H n)))

omit [OpensMeasurableSpace Y] [IsFiniteMeasure ν] [IsManifold 𝓘(ℂ,H n) ∞ Y] in
theorem dc_power {a : Kahler.Background (H n) Y}
    (m : Kahler.Model C (id : Y → Y) ν a (LinearEquiv.refl ℂ (H n))) (k : ℕ) : m.D.dc (m.Ω ^ k) = 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h := m.D.dc_mul 1 1
    rw [one_mul,mul_one,map_one m.D.parity,one_mul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  | succ k ih => rw [pow_succ,m.D.dc_mul,ih,m.dc_closed,zero_mul,mul_zero,zero_add]

omit [OpensMeasurableSpace Y] [IsFiniteMeasure ν] in
/-- Use the compact Stokes theorem for d and dᶜ on the product gT.
The derivatives go onto g since T is closed for both differentials. -/
theorem transfer_integral (T : m.B) (hd : m.D.d T = 0) (hc : m.D.dc T = 0)
    (g : Y → ℝ) (hg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g) (hk : HasCompactSupport g) :
    tsupport (m.coeff (m.D.ddc (m.lift g) * T)) ⊆ tsupport g ∧
    ∀ (f : Y → ℝ), ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f →
      (∫ y, g y * m.coeff (m.D.ddc (m.lift f) * T) y ∂ν) =
       ∫ y, f y * m.coeff (m.D.ddc (m.lift g) * T) y ∂ν := by
  have hr : Regular (H n) (id : Y → Y) g := fun y => Coordinates.smooth_pull (hg y)
  let L := m.lift g * T
  have hs : m.rep.support L ⊆ tsupport g := by
    rw [m.supp]
    apply closure_mono
    intro y hy hy'
    apply hy
    unfold L
    rw [map_mul,m.value hr,id_eq,
        show g y = 0 from hy',Complex.ofReal_zero,put_scalar,map_zero,zero_mul]
  have hL := hk.of_isClosed_subset (m.rep.closed _) hs
  let B := m.D.ddc (m.lift g) * T
  have hB : m.rep.support B ⊆ tsupport g := by
    unfold B
    rw [← m.D.ddc_mul_closed hd hc]
    exact (m.rep.dsupp _).trans ((m.rep.dcsupp _).trans hs)
  refine ⟨(m.support_coeff B).trans hB,?_⟩
  intro f hf
  have hf' : Regular (H n) (id : Y → Y) f := fun y => Coordinates.smooth_pull (hf y)
  have eq := m.rep.transfer (m.even hf') hL hd hc
  rw [m.integral _ (m.rep.integration.mul_left _ (b := L) hL),
    m.integral _ (m.rep.integration.mul_left _ (b := B)
      (hk.of_isClosed_subset (m.rep.closed _) hB))] at eq
  change (∫ y, m.coeff (m.D.ddc (m.lift f) * (m.lift g * T)) y ∂ν) =
    ∫ y, m.coeff (m.lift f * B) y ∂ν at eq
  rw [← mul_assoc,m.lift_comm hr,mul_assoc] at eq
  simp_rw [m.lift_mul hr,m.lift_mul hf',id_eq] at eq
  exact eq

omit [OpensMeasurableSpace Y] [IsFiniteMeasure ν] in
private theorem closed_test (p : Y → Fiber n) (hp : Measurable p)
    (hb : ∃ b : Y → ℝ, Continuous b ∧ ∀ y, ‖p y‖ ≤ b y)
    (T : m.B) (hd : m.D.d T = 0) (hc : m.D.dc T = 0)
    (he : ∀ (f : Y → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) y,
      m.coeff (m.D.ddc (m.lift f) * T) y = ⟪R.value (hess f hf) y,p y⟫_ℝ) :
    TestDirection R ν p := by
  refine ⟨hp,hb,?_⟩
  intro g hg hk
  obtain ⟨hs,ht⟩ := transfer_integral m T hd hc g hg hk
  refine ⟨m.coeff (m.D.ddc (m.lift g) * T),m.continuous _,hs,?_⟩
  intro f hf
  simpa only [he f hf] using ht f hf

include m in
theorem trace_test (hn : 2 ≤ n) : TestDirection R ν (fun _ => traceDirection n) := by
  apply closed_test R m _ measurable_const
    ⟨fun _ => ‖traceDirection n‖,continuous_const,fun _ => le_rfl⟩
    (m.Ω ^ (n-1)) (m.d_omega_power _) (dc_power m _)
  intro f hf y
  have hr : Regular (H n) (id : Y → Y) f := fun x => Coordinates.smooth_pull (hf x)
  have e := Lecture.read_trace (m.reading hr y) (by omega : 1 ≤ n)
    (M := m.D.ddc (m.lift f)) (Z := m.Ω ^ (n-1))
    (m.ddc hr y) ((hr y).real) (by rw [map_pow]; exact congrArg (· ^ _) (m.omega_eval y))
  change m.coeff _ _ = _ at e
  rw [e,traceDirection,real_inner_smul_right,unitTrace_inner,Reader.value,
    readAt_contract κ (by omega) (R.inside _)]
  simp [hess,traceDensity,Background.frame_spec,Complex.mul_re,curvatureTrace]

include m in
theorem mixed_test (hn : 2 ≤ n) (v : Y → ℝ) (hv : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v) :
    TestDirection R ν (fun y => mixedDirection (R.value (hess v hv) y)) := by
  let a := hess v hv
  have hm : Measurable (R.value a) := R.measurable a
  have hb := R.norm_continuous hn a
  let T := m.D.ddc (m.lift v) * m.Ω ^ (n-2)
  refine closed_test R m _ ?_ ?_ T ?_ ?_ ?_
  rotate_left 4
  · intro f hf y
    have hr : Regular (H n) (id : Y → Y) f := fun x => Coordinates.smooth_pull (hf x)
    have hs : Regular (H n) (id : Y → Y) v := fun x => Coordinates.smooth_pull (hv x)
    have e := Lecture.read_mixed (m.reading hr y) hn
      (M := m.D.ddc (m.lift f)) (N := m.D.ddc (m.lift v)) (W := m.Ω ^ (n-2))
      (m.ddc hr y) (hr y).real (m.ddc hs y) (hs y).real
      (by rw [map_pow]; exact congrArg (· ^ _) (m.omega_eval y))
    change m.coeff _ _ = _ at e
    unfold T
    rw [e,mixedDirection_inner,Reader.value,Reader.value,
      readAt_contract κ (by omega) (R.inside _),readAt_contract κ (by omega) (R.inside _),
      readAt_inner κ hn (R.inside _),
      ← trace_difference κ.toBackground (LinearEquiv.refl ℂ (H n)) _ _ (hess v hv).property.1]
    simp [hess,traceIntegrand,mixedDensity,Complex.mul_re]
  · exact (measurable_const (a := ((n-2).factorial : ℝ))).smul
      (((contract.continuous.measurable.comp hm).smul (measurable_const (a := unitTrace n))).sub hm)
  · refine ⟨fun x => ‖((n-2).factorial : ℝ)‖ *
        (‖(contract (n := n))‖ * ‖R.value a x‖ * ‖unitTrace n‖ + ‖R.value a x‖),?_,?_⟩
    · exact continuous_const.mul (((continuous_const.mul hb).mul continuous_const).add hb)
    · intro y
      rw [mixedDirection,norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      rw [norm_smul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (contract.le_opNorm _) (norm_nonneg _)) _
  · unfold T
    rw [m.D.d_mul,m.D.d_ddc,m.d_omega_power,zero_mul,mul_zero,zero_add]
  · unfold T
    rw [m.D.dc_mul,m.D.dc_ddc,dc_power m,zero_mul,mul_zero,zero_add]

end DivisorNeighborhoods.Trace.Tensor

