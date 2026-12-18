module

public import DivisorNeighborhoods.Forms
public import DivisorNeighborhoods.MassIntegrals

/-!
# From Stokes on forms to scalar mass estimates (v7, §4)

The coefficient of the top degree part of a form is taken relative to ν.
The compatibility of this coefficient with integration is needed only on
compact supports. The cutoffs and the potential themselves need not have
compact support on the punctured neighborhood.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace DivisorNeighborhoods.Transfer

open Forms Mass

variable {A : Type*} [Ring A] {X : Type*} [MeasurableSpace X]
    {D : Calculus A} {I : Integration D} {ν : Measure X}
    {u ψ : X → ℝ} {χ : ℝ → ℝ} {f : X → ℝ≥0∞} {s C μ b : ℝ}

/-- Coefficients relative to volume on the punctured neighborhood.
V represents the function u as a zero-form. -/
structure Volume (I : Integration D) (ν : Measure X) (u : X → ℝ) where
  coeff : A → X → ℝ
  V : A
  even : D.parity V = V
  times : ∀ β x, coeff (V * β) x = u x * coeff β x
  dc_compact : ∀ {β}, I.compact β → I.compact (D.dc β)
  integrable : ∀ {β}, I.compact β → Integrable (coeff β) ν
  represents : ∀ {β}, I.compact β → I.integral β = ∫ x, coeff β x ∂ν

namespace Volume

variable (v : Volume I ν u) {a T R : A}

/-- A transfer of ddᶜ produces a compactly supported form even though
the weight u itself may grow without bound. -/
theorem compact_rhs (hs : I.compact (a * T)) (hd : D.d T = 0) (hc : D.dc T = 0)
    (hr : D.ddc a = R) : I.compact (v.V * (R * T)) := by
  rw [← hr, ← D.ddc_mul_closed hd hc]
  exact I.mul_left _ (I.derivative (v.dc_compact hs))

theorem integrable_rhs (hs : I.compact (a * T)) (hd : D.d T = 0) (hc : D.dc T = 0)
    (hr : D.ddc a = R) : Integrable (fun x => u x * v.coeff (R * T) x) ν := by
  simpa only [show v.coeff (v.V * (R * T)) = fun x => u x * v.coeff (R * T) x from
    funext (v.times _)] using v.integrable (v.compact_rhs hs hd hc hr)

/-- Scalar version of the transfer, derived from the two Stokes identities. -/
theorem transfer (hs : I.compact (a * T)) (hd : D.d T = 0) (hc : D.dc T = 0)
    (hr : D.ddc a = R) :
    (∫ x, v.coeff (D.ddc v.V * (a * T)) x ∂ν) = ∫ x, u x * v.coeff (R * T) x ∂ν := by
  rw [← v.represents (I.mul_left (D.ddc v.V) hs), I.transfer v.even hs hd hc, hr,
    v.represents (v.compact_rhs hs hd hc hr)]
  simp_rw [v.times]

end Volume

/-- Form data at one level. W and Z denote ω^(n−2) and ω^(n−1).
H and K represent χ(s−ψ) and κ(ψ−s), with subscripts denoting ordinary
derivatives evaluated at the same arguments. -/
structure Level (v : Volume I ν u) (ψ : X → ℝ) (χ : ℝ → ℝ) (s : ℝ) where
  W : A
  Z : A
  P : A
  H : A
  H₁ : A
  H₂ : A
  K : A
  K₁ : A
  K₂ : A
  dW : D.d W = 0
  dcW : D.dc W = 0
  dZ : D.d Z = 0
  dcZ : D.dc Z = 0
  weight : ∀ β x, v.coeff (H * β) x = χ (s - ψ x) * v.coeff β x
  comm : D.ddc v.V * H = H * D.ddc v.V
  dcH : D.dc H = -(H₁ * D.dc P)
  dH₁ : D.d H₁ = -(H₂ * D.d P)
  evenH₁ : D.parity H₁ = H₁
  dcK : D.dc K = K₁ * D.dc P
  dK : D.d K = K₁ * D.d P
  dK₁ : D.d K₁ = K₂ * D.d P
  evenK : D.parity K = K
  evenK₁ : D.parity K₁ = K₁
  swap : D.dc P * D.d P = -(D.d P * D.dc P)
  alt : D.dc P * D.dc P = 0
  commuteθ : D.ddc P * D.dc P = D.dc P * D.ddc P
  supportH : I.compact (H * (D.ddc v.V * W))
  supportP : I.compact (K * (D.d P * D.dc P) * W)
  supportK : I.compact (K * Z)

namespace Level

variable {v : Volume I ν u} (q : Level v ψ χ s)

def firstForm : A := q.H₂ * (D.d q.P * D.dc q.P) - q.H₁ * D.ddc q.P
def radialForm : A := -(q.K₁ * (D.d q.P * D.dc q.P) * D.ddc q.P) -
    q.K * (D.ddc q.P * D.ddc q.P)
def traceForm : A := q.K₂ * (D.d q.P * D.dc q.P) + q.K₁ * D.ddc q.P

theorem first_id : D.ddc q.H = q.firstForm := D.first_cutoff q.dcH q.dH₁ q.evenH₁

theorem radial_id : D.ddc (q.K * (D.d q.P * D.dc q.P)) = q.radialForm :=
  D.band_identity q.evenK q.dcK q.dK q.swap q.alt q.commuteθ

theorem trace_id : D.ddc q.K = q.traceForm := D.second_cutoff q.dcK q.dK₁ q.evenK₁

theorem dclosed : D.d (D.ddc v.V * q.W) = 0 := by
  rw [D.d_mul, D.d_ddc, q.dW, zero_mul, mul_zero, zero_add]

theorem dcclosed : D.dc (D.ddc v.V * q.W) = 0 := by
  rw [D.dc_mul, D.dc_ddc, q.dcW, zero_mul, mul_zero, zero_add]

def bulk := v.coeff (D.ddc v.V * (D.ddc v.V * q.W))
def first := v.coeff (q.firstForm * (D.ddc v.V * q.W))
def radial := v.coeff (D.ddc v.V * (q.K * (D.d q.P * D.dc q.P) * q.W))
def trace := v.coeff (D.ddc v.V * (q.K * q.Z))
def dradial := v.coeff (q.radialForm * q.W)
def dtrace := v.coeff (q.traceForm * q.Z)

/-- Only pointwise conditions on the densities. No integral equalities
or bounds are assumed. -/
structure Bounds (f : X → ℝ≥0∞) (C μ : ℝ) : Prop where
  bulk_nonneg : ∀ x, 0 ≤ q.bulk x
  density : ∀ x, f x = ENNReal.ofReal (q.bulk x)
  radial_nonneg : ∀ x, 0 ≤ q.radial x
  trace_nonneg : ∀ x, 0 ≤ q.trace x
  off_band : ∀ x ∉ band ψ s, q.first x = 0 ∧ q.dradial x = 0 ∧ q.dtrace x = 0
  first_bound : ∀ x ∈ band ψ s, q.first x ≤ C * (q.radial x + Real.exp (-μ * s) * q.trace x)
  dradial_bound : ∀ x ∈ band ψ s, q.dradial x ≤ C * Real.exp (-(μ - 1) * s)
  dtrace_bound : ∀ x ∈ band ψ s, q.dtrace x ≤ C * Real.exp s

/-- Equation (4.10), including the passage from the extended integral
to a signed integral via compact support and positivity. -/
theorem first_transfer (hχ : Mass.Cutoff χ) (h : q.Bounds f C μ) :
    truncated ν f ψ χ s = ENNReal.ofReal (∫ x, u x * q.first x ∂ν) := by
  unfold first
  rw [← v.transfer q.supportH q.dclosed q.dcclosed q.first_id]
  have hw (x : X) : v.coeff (D.ddc v.V * (q.H * (D.ddc v.V * q.W))) x =
      χ (s - ψ x) * q.bulk x := by
    rw [← mul_assoc, q.comm, mul_assoc, q.weight]
    rfl
  rw [ofReal_integral_eq_lintegral_ofReal (v.integrable (I.mul_left _ q.supportH))
    (Eventually.of_forall fun x => (hw x).symm ▸ mul_nonneg (hχ.nonneg _) (h.bulk_nonneg x))]
  unfold truncated
  apply lintegral_congr
  intro x
  rw [hw, ENNReal.ofReal_mul (hχ.nonneg _), h.density]

/-- The three scalar identities required by the mass proof follow from
Stokes, the cutoff rules and compact support. -/
def toBandData (hχ : Mass.Cutoff χ) (h : q.Bounds f C μ) :
    BandData ν u ψ (truncated ν f ψ χ s) C μ s where
  first := q.first
  radial := q.radial
  trace := q.trace
  dradial := q.dradial
  dtrace := q.dtrace
  int_first := v.integrable_rhs q.supportH q.dclosed q.dcclosed q.first_id
  int_radial := v.integrable (I.mul_left _ q.supportP)
  int_trace := v.integrable (I.mul_left _ q.supportK)
  int_dradial := v.integrable_rhs q.supportP q.dW q.dcW q.radial_id
  int_dtrace := v.integrable_rhs q.supportK q.dZ q.dcZ q.trace_id
  first_ibp := q.first_transfer hχ h
  radial_ibp := v.transfer q.supportP q.dW q.dcW q.radial_id
  trace_ibp := v.transfer q.supportK q.dZ q.dcZ q.trace_id
  radial_nonneg := h.radial_nonneg
  trace_nonneg := h.trace_nonneg
  off_band := h.off_band
  first_bound := h.first_bound
  dradial_bound := h.dradial_bound
  dtrace_bound := h.dtrace_bound

end Level

/-- This provides the data field used in the growth criterion. -/
theorem band_data (v : Volume I ν u) (hχ : Mass.Cutoff χ)
    (hlevels : ∀ᶠ s in atTop, ∃ q : Level v ψ χ s, q.Bounds f C μ) :
    ∀ᶠ s in atTop, Nonempty (BandData ν u ψ (truncated ν f ψ χ s) C μ s) := by
  filter_upwards [hlevels] with s hs
  obtain ⟨q, hq⟩ := hs
  exact ⟨q.toBandData hχ hq⟩

/-- Combining the three transfers with the finite volume argument. -/
theorem band_estimates [IsFiniteMeasure ν] {B : ℝ} (v : Volume I ν u)
    (hχ : Mass.Cutoff χ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hgrowth : ∀ᶠ s : ℝ in atTop, ∀ x ∈ band ψ s,
      0 ≤ u x ∧ u x ≤ B * Real.exp (b * s / 2))
    (hlevels : ∀ᶠ s in atTop, ∃ q : Level v ψ χ s, q.Bounds f C μ) :
    BandEstimates (truncated ν f ψ χ) μ b :=
  BandEstimates.of_integrations hC hB hgrowth (band_data v hχ hlevels)

end DivisorNeighborhoods.Transfer
