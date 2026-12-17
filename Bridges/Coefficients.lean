module

public import DivisorNeighborhoods.Transfer
public import DivisorNeighborhoods.Growth
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Pointwise estimates for the two integrations by parts in §4

The scalar `T` bounds the curvature and `G` bounds the squared differential of
the logarithmic weight in a chart. The chart may be chosen separately at each
point. No bound on the complex Hessian of the potential is used.

`levels_of_axes` starts with the norms of a real differential and an
alternating curvature form, and the identities for the top coefficients
in two unitary frames. It produces the level hypothesis in the growth
criterion with a single constant for all large levels.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

namespace DivisorNeighborhoods.Coefficients

open Forms Mass Transfer

variable {R : Type*} [Ring R] {X : Type*} [MeasurableSpace X]
    {D : Calculus R} {I : Integration D} {ν : Measure X}
    {u ψ : X → ℝ} {χ : ℝ → ℝ} {f : X → ℝ≥0∞} {s A C μ T G : ℝ}
    {v : Volume I ν u} {q : Level v ψ χ s}

/-- The three local wedge estimates before using the exponential bounds
in (4.11). The last two apply to signed coefficients. -/
structure AtPoint (q : Level v ψ χ s) (x : X) (A T G : ℝ) : Prop where
  first_bound : q.first x ≤ A * (q.radial x + T * q.trace x)
  dradial_bound : q.dradial x ≤ A * (G * T + T ^ 2)
  dtrace_bound : q.dtrace x ≤ A * (G + T)

/-- Positivity, the density normalization and support of the differentiated
cutoffs. Bounds on the band itself are supplied separately. -/
structure Estimates (q : Level v ψ χ s) (f : X → ℝ≥0∞) : Prop where
  bulk_nonneg : ∀ x, 0 ≤ q.bulk x
  density : ∀ x, f x = ENNReal.ofReal (q.bulk x)
  radial_nonneg : ∀ x, 0 ≤ q.radial x
  trace_nonneg : ∀ x, 0 ≤ q.trace x
  off_band : ∀ x ∉ band ψ s, q.first x = 0 ∧ q.dradial x = 0 ∧ q.dtrace x = 0

/-- A common constant in (4.12), (4.14) and (4.15). -/
def B (A C : ℝ) : ℝ := A * (1 + 2 * C + 2 * C ^ 2)

theorem B_nonneg (hA : 0 ≤ A) (hC : 0 ≤ C) : 0 ≤ B A C := by
  unfold B
  positivity

theorem sum_bound (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (ht : T ≤ C * Real.exp (-μ * s)) (hg : G ≤ C * Real.exp s) :
    G + T ≤ 2 * C * Real.exp s := by
  have he : Real.exp (-μ * s) ≤ Real.exp s :=
    Real.exp_le_exp.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) hs).trans hs)
  exact (add_le_add hg (ht.trans (mul_le_mul_of_nonneg_left he hC))).trans_eq (by ring)

/-- Both terms in (4.13) carry a curvature factor. One such factor
contributes the full exponential decay even on the transition bands. -/
theorem product_bound (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (hT : 0 ≤ T) (ht : T ≤ C * Real.exp (-μ * s)) (hg : G ≤ C * Real.exp s) :
    G * T + T ^ 2 ≤ 2 * C ^ 2 * Real.exp (-(μ - 1) * s) := by
  calc
    _ = (G + T) * T := by ring
    _ ≤ 2 * C * Real.exp s * (C * Real.exp (-μ * s)) :=
      mul_le_mul (sum_bound hC hμ hs ht hg) ht hT (by positivity)
    _ = _ := by rw [show -(μ - 1) * s = s + -μ * s by ring, Real.exp_add]; ring

/-- Substitute the pointwise chart estimates (4.11) into the three
coefficient inequalities. The witnesses `T` and `G` need no regularity. -/
theorem Estimates.bounds (h : Estimates q f) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (hloc : ∀ x ∈ band ψ s, ∃ T G : ℝ, 0 ≤ T ∧ 0 ≤ G ∧
      T ≤ C * Real.exp (-μ * s) ∧ G ≤ C * Real.exp s ∧ AtPoint q x A T G) :
    q.Bounds f (B A C) μ := by
  have h₁ : A ≤ B A C := by
    unfold B
    exact le_mul_of_one_le_right hA (by nlinarith [sq_nonneg C])
  have h₂ : A * (2 * C) ≤ B A C :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg C]) hA
  have h₃ : A * (2 * C ^ 2) ≤ B A C :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨h.bulk_nonneg, h.density, h.radial_nonneg, h.trace_nonneg, h.off_band, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨T, G, _, _, ht, _, hp⟩ := hloc x hx
    apply hp.first_bound.trans
    have hAC : A * C ≤ B A C := (mul_le_mul_of_nonneg_left (by linarith : C ≤ 2 * C) hA).trans h₂
    rw [mul_add, mul_add, ← mul_assoc A T, ← mul_assoc (B A C)]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (h.radial_nonneg x))
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht hA).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le))
        (h.trace_nonneg x))
  · intro x hx
    obtain ⟨T, G, hT, _, ht, hg, hp⟩ := hloc x hx
    refine hp.dradial_bound.trans ((mul_le_mul_of_nonneg_left
      (product_bound hC hμ hs hT ht hg) hA).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
  · intro x hx
    obtain ⟨T, G, _, _, ht, hg, hp⟩ := hloc x hx
    refine hp.dtrace_bound.trans ((mul_le_mul_of_nonneg_left
      (sum_bound hC hμ hs ht hg) hA).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le

section Cutoffs

private theorem constant_derivs {g : ℝ → ℝ} {a t : ℝ}
    (h : g =ᶠ[𝓝 t] fun _ => a) : deriv g t = 0 ∧ deriv (deriv g) t = 0 := by
  rw [h.deriv_eq, h.deriv.deriv_eq, deriv_const', deriv_const']
  exact ⟨rfl, rfl⟩

/-- Both derivatives vanish beyond the inner band. -/
theorem inner_zero (h : Mass.Cutoff χ) {t : ℝ} (ht : 1 < |t|) :
    deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := by
  rcases lt_abs.mp ht with hp | hn
  · exact constant_derivs ((lt_mem_nhds hp).mono fun x hx => h.right x hx.le)
  · have ht' : t < -1 := by linarith
    exact constant_derivs ((gt_mem_nhds ht').mono fun x hx => h.left x hx.le)

/-- The outer cutoff and both derivatives vanish outside the width-three band. -/
theorem outer_zero (h : Mass.Cutoff χ) {t : ℝ} (ht : 3 < |t|) :
    kappa χ t = 0 ∧ deriv (kappa χ) t = 0 ∧ deriv (deriv (kappa χ)) t = 0 := by
  have he : kappa χ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with x hx
    exact h.kappa_zero hx.le
  exact ⟨h.kappa_zero ht.le, constant_derivs he⟩

private theorem derivative_bounds {g : ℝ → ℝ} {r : ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hz : ∀ t, r < |t| → deriv g t = 0 ∧ deriv (deriv g) t = 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t, |deriv g t| ≤ L ∧ |deriv (deriv g) t| ≤ L := by
  have hd := (contDiff_infty_iff_deriv.mp hg).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    hdd.continuous.continuousOn
  refine ⟨max 1 (max a b), le_max_left _ _, fun t => ?_⟩
  rcases le_or_gt |t| r with ht | ht
  · exact ⟨(ha t (abs_le.mp ht)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hb t (abs_le.mp ht)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · rw [(hz t ht).1, (hz t ht).2, abs_zero]
    exact ⟨zero_le_one.trans (le_max_left _ _), zero_le_one.trans (le_max_left _ _)⟩

/-- A single constant for the two derivatives of each cutoff. The factor
κ on the inner derivatives is necessary to keep the Hessian unbounded. -/
structure CutoffBounds (χ : ℝ → ℝ) (L : ℝ) : Prop where
  cutoff : Mass.Cutoff χ
  one_le : 1 ≤ L
  inner : ∀ t, |deriv χ (-t)| ≤ L * kappa χ t ∧
    |deriv (deriv χ) (-t)| ≤ L * kappa χ t
  outer : ∀ t, |deriv (kappa χ) t| ≤ L ∧ |deriv (deriv (kappa χ)) t| ≤ L

/-- Smoothness and the two constant tails give all derivative bounds.
The same constant works at every level and in every chart. -/
theorem cutoff_bounds (h : Mass.Cutoff χ) (hc : ContDiff ℝ ∞ χ) :
    ∃ L, CutoffBounds χ L := by
  have hk : ContDiff ℝ ∞ (kappa χ) :=
    (hc.comp (contDiff_const.sub contDiff_id)).sub (hc.comp (contDiff_const.sub contDiff_id))
  obtain ⟨a, ha, hχ⟩ := derivative_bounds (r := 1) hc (fun _ => inner_zero h)
  obtain ⟨b, _, hκ⟩ := derivative_bounds (r := 3) hk (fun _ ht => (outer_zero h ht).2)
  refine ⟨max a b, h, ha.trans (le_max_left _ _), fun t => ?_, fun t =>
    ⟨(hκ t).1.trans (le_max_right _ _), (hκ t).2.trans (le_max_right _ _)⟩⟩
  exact ⟨h.dominated_by_kappa (fun z => (hχ z).1.trans (le_max_left _ _))
      (fun _ hz => (inner_zero h hz).1) t,
    h.dominated_by_kappa (fun z => (hχ z).2.trans (le_max_left _ _))
      (fun _ hz => (inner_zero h hz).2) t⟩

end Cutoffs

section Evaluation

variable (q)

/-- The unweighted positive (1,1)-form dψ ∧ dᶜψ. -/
def gradient := D.d q.P * D.dc q.P

/-- Coefficients before multiplication by cutoffs, with the volume
normalization of the transfer. -/
def radial := v.coeff (gradient q * (D.ddc v.V * q.W))
def trace := v.coeff (D.ddc v.V * q.Z)
def mixed := v.coeff (D.ddc q.P * (D.ddc v.V * q.W))
def gradientCurvature := v.coeff (gradient q * (D.ddc q.P * q.W))
def curvatureSquare := v.coeff (D.ddc q.P * (D.ddc q.P * q.W))
def gradientTrace := v.coeff (gradient q * q.Z)
def curvatureTrace := v.coeff (D.ddc q.P * q.Z)

/-- Pointwise rules for extracting top coefficients. Only a zero-form
and a two-form need to commute with the Hessian of the potential. -/
structure Evaluation (q : Level v ψ χ s) : Prop where
  sub : ∀ a b x, v.coeff (a - b) x = v.coeff a x - v.coeff b x
  H₁ : ∀ b x, v.coeff (q.H₁ * b) x = deriv χ (s - ψ x) * v.coeff b x
  H₂ : ∀ b x, v.coeff (q.H₂ * b) x = deriv (deriv χ) (s - ψ x) * v.coeff b x
  K : ∀ b x, v.coeff (q.K * b) x = kappa χ (ψ x - s) * v.coeff b x
  K₁ : ∀ b x, v.coeff (q.K₁ * b) x = deriv (kappa χ) (ψ x - s) * v.coeff b x
  K₂ : ∀ b x, v.coeff (q.K₂ * b) x = deriv (deriv (kappa χ)) (ψ x - s) * v.coeff b x
  commuteK : D.ddc v.V * q.K = q.K * D.ddc v.V
  commuteG : D.ddc v.V * gradient q = gradient q * D.ddc v.V

variable {q}

namespace Evaluation

theorem neg (e : Evaluation q) (a : R) (x : X) : v.coeff (-a) x = -v.coeff a x := by
  have hz := e.sub a a x
  rw [sub_self, sub_self] at hz
  rw [← zero_sub, e.sub, hz, zero_sub]

theorem first_eq (e : Evaluation q) (x : X) :
    q.first x = deriv (deriv χ) (s - ψ x) * radial q x - deriv χ (s - ψ x) * mixed q x := by
  rw [Level.first, Level.firstForm, sub_mul, e.sub, mul_assoc, mul_assoc q.H₁, e.H₂, e.H₁]
  rfl

theorem radial_eq (e : Evaluation q) (x : X) :
    q.radial x = kappa χ (ψ x - s) * radial q x := by
  change v.coeff (D.ddc v.V * (q.K * gradient q * q.W)) x = _
  rw [← mul_assoc, ← mul_assoc, e.commuteK, mul_assoc q.K, e.commuteG, mul_assoc, e.K, mul_assoc]
  rfl

theorem trace_eq (e : Evaluation q) (x : X) :
    q.trace x = kappa χ (ψ x - s) * trace q x := by
  rw [Level.trace, ← mul_assoc, e.commuteK, mul_assoc, e.K]
  rfl

theorem dradial_eq (e : Evaluation q) (x : X) :
    q.dradial x = -(deriv (kappa χ) (ψ x - s) * gradientCurvature q x) -
      kappa χ (ψ x - s) * curvatureSquare q x := by
  rw [Level.dradial, Level.radialForm, sub_mul, neg_mul, e.sub, e.neg]
  simp only [mul_assoc, e.K₁, e.K, gradientCurvature, curvatureSquare, gradient]

theorem dtrace_eq (e : Evaluation q) (x : X) :
    q.dtrace x = deriv (deriv (kappa χ)) (ψ x - s) * gradientTrace q x +
      deriv (kappa χ) (ψ x - s) * curvatureTrace q x := by
  rw [Level.dtrace, Level.traceForm, add_mul, ← sub_neg_eq_add, e.sub, e.neg,
    sub_neg_eq_add, mul_assoc, mul_assoc q.K₁, e.K₂, e.K₁]
  rfl

theorem off_band (e : Evaluation q) (hχ : Mass.Cutoff χ) (x : X) (hx : x ∉ band ψ s) :
    q.first x = 0 ∧ q.dradial x = 0 ∧ q.dtrace x = 0 := by
  have ht : 3 < |ψ x - s| := lt_of_not_ge hx
  obtain ⟨h₀, h₁, h₂⟩ := outer_zero hχ ht
  obtain ⟨h₃, h₄⟩ := inner_zero hχ (show 1 < |s - ψ x| by rw [abs_sub_comm]; linarith)
  simp only [e.first_eq, e.dradial_eq, e.dtrace_eq, h₀, h₁, h₂, h₃, h₄, zero_mul,
    neg_zero, sub_self, add_zero, and_self]

/-- Positivity of the two unweighted coefficients is needed only in the
band. Outside it the cutoff vanishes. -/
theorem estimates (e : Evaluation q) (hχ : Mass.Cutoff χ)
    (hb : ∀ x, 0 ≤ q.bulk x) (hf : ∀ x, f x = ENNReal.ofReal (q.bulk x))
    (hp : ∀ x ∈ band ψ s, 0 ≤ radial q x ∧ 0 ≤ trace q x) : Estimates q f := by
  have hpos (x : X) : 0 ≤ q.radial x ∧ 0 ≤ q.trace x := by
    rw [e.radial_eq, e.trace_eq]
    by_cases hx : x ∈ band ψ s
    · exact ⟨mul_nonneg (hχ.kappa_bounds _).1 (hp x hx).1,
        mul_nonneg (hχ.kappa_bounds _).1 (hp x hx).2⟩
    · simp [hχ.kappa_zero (le_of_lt (show 3 < |ψ x - s| from lt_of_not_ge hx))]
  exact ⟨hb, hf, fun x => (hpos x).1, fun x => (hpos x).2, e.off_band hχ⟩

end Evaluation
end Evaluation

section Wedges

variable {J L : ℝ} {x : X}

/-- The raw wedge inequalities in a local frame. The mixed coefficient
is controlled by the trace of the positive Hessian, which may be arbitrarily
large. `J` includes the normalization of top degree forms in this frame. -/
structure WedgeBounds (q : Level v ψ χ s) (x : X) (J T G : ℝ) : Prop where
  radial_nonneg : 0 ≤ radial q x
  trace_nonneg : 0 ≤ trace q x
  mixed_le : |mixed q x| ≤ J * (T * trace q x)
  gradient_curvature_le : |gradientCurvature q x| ≤ J * (G * T)
  curvature_square_le : |curvatureSquare q x| ≤ J * T ^ 2
  gradient_trace_le : |gradientTrace q x| ≤ J * G
  curvature_trace_le : |curvatureTrace q x| ≤ J * T

private theorem abs_product {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a * b| ≤ c * d := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Apply the cutoff inequalities to the three expanded coefficients.
In particular the `κ'` term in (4.13) is retained. -/
theorem WedgeBounds.atPoint (w : WedgeBounds q x J T G)
    (e : Evaluation q) (h : CutoffBounds χ L) (hJ : 1 ≤ J) :
    AtPoint q x (L * J) T G := by
  obtain ⟨hk, hk'⟩ := h.cutoff.kappa_bounds (ψ x - s)
  obtain ⟨h₁, h₂⟩ := h.inner (ψ x - s)
  rw [neg_sub] at h₁ h₂
  obtain ⟨k₁, k₂⟩ := h.outer (ψ x - s)
  have hkL : |kappa χ (ψ x - s)| ≤ L := (abs_of_nonneg hk).le.trans (hk'.trans h.one_le)
  constructor
  · rw [e.first_eq, e.radial_eq, e.trace_eq]
    have hr : |radial q x| ≤ J * radial q x :=
      (abs_of_nonneg w.radial_nonneg).le.trans (le_mul_of_one_le_left w.radial_nonneg hJ)
    exact (le_abs_self _).trans ((abs_sub _ _).trans
      ((add_le_add (abs_product h₂ hr) (abs_product h₁ w.mixed_le)).trans_eq (by ring)))
  · rw [e.dradial_eq]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_neg]
    exact (add_le_add (abs_product k₁ w.gradient_curvature_le)
      (abs_product hkL w.curvature_square_le)).trans_eq (by ring)
  · rw [e.dtrace_eq]
    exact (le_abs_self _).trans ((abs_add_le _ _).trans
      ((add_le_add (abs_product k₂ w.gradient_trace_le)
        (abs_product k₁ w.curvature_trace_le)).trans_eq (by ring)))

/-- Assemble all conditions of `Transfer.Level.Bounds` from the density
normalization and pointwise estimates in unweighted local frames. -/
theorem Evaluation.bounds (e : Evaluation q) (h : CutoffBounds χ L)
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (hb : ∀ x, 0 ≤ q.bulk x) (hf : ∀ x, f x = ENNReal.ofReal (q.bulk x))
    (hloc : ∀ x ∈ band ψ s, ∃ T G : ℝ, 0 ≤ T ∧ 0 ≤ G ∧
      T ≤ C * Real.exp (-μ * s) ∧ G ≤ C * Real.exp s ∧ WedgeBounds q x J T G) :
    q.Bounds f (B (L * J) C) μ := by
  have hp : ∀ x ∈ band ψ s, 0 ≤ radial q x ∧ 0 ≤ trace q x := by
    intro x hx
    obtain ⟨_, _, _, _, _, _, w⟩ := hloc x hx
    exact ⟨w.radial_nonneg, w.trace_nonneg⟩
  apply (e.estimates h.cutoff hb hf hp).bounds
    (mul_nonneg (zero_le_one.trans h.one_le) (zero_le_one.trans hJ)) hC hμ hs
  intro x hx
  obtain ⟨T, G, ht, hg, ht', hg', w⟩ := hloc x hx
  exact ⟨T, G, ht, hg, ht', hg', w.atPoint e h hJ⟩

end Wedges

section Frames

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι → ℝ} {x : X}

/-- In a unitary frame diagonalizing the first factor, only the diagonal
of the second factor contributes to its wedge against ω^(n−2). -/
def pair (a b : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else a i * b j

theorem pair_nonneg (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ pair a b := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact le_rfl
  · exact mul_nonneg (ha i) (hb j)

omit [DecidableEq ι] in
private theorem sum_abs_bound (h : ∀ i, |a i| ≤ T) :
    ∑ i, |a i| ≤ (Fintype.card ι : ℝ) * T := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The estimate important for the mixed term. No uniform bound for
the first factor is required. -/
theorem pair_bound (hb : ∀ i, |b i| ≤ T) :
    |pair a b| ≤ (Fintype.card ι : ℝ) * T * ∑ i, |a i| := by
  rw [mul_comm, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_abs_bound hb) (abs_nonneg (a i))))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  split
  · rw [abs_zero]
    positivity
  · exact (abs_mul _ _).le

theorem pair_bound₂ (ha : ∀ i, |a i| ≤ T) (hb : ∀ i, |b i| ≤ G) (hg : 0 ≤ G) :
    |pair a b| ≤ (Fintype.card ι : ℝ) ^ 2 * (G * T) :=
  (pair_bound hb).trans ((mul_le_mul_of_nonneg_left (sum_abs_bound ha)
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) * G)).trans_eq (by ring))

/-- The normalization of the (n−2)-fold power of ω in §4. -/
def wFactor (ι : Type*) [Fintype ι] : ℝ :=
  (Nat.factorial (Fintype.card ι - 2) : ℝ)

/-- The normalization of the (n−1)-fold power of ω in §4. -/
def zFactor (ι : Type*) [Fintype ι] : ℝ :=
  (Nat.factorial (Fintype.card ι - 1) : ℝ)

/-- A common dimension-dependent coefficient, independent of the point
and the level. -/
def frameConstant (ι : Type*) [Fintype ι] : ℝ :=
  let n : ℝ := Fintype.card ι
  max 1 (max (wFactor ι * n) (max (wFactor ι * n ^ 2) (zFactor ι * n)))

theorem one_le_frameConstant (ι : Type*) [Fintype ι] : 1 ≤ frameConstant ι :=
  le_max_left _ _

/-- Two independent choices of unitary frame at a point. The first
diagonalizes ddᶜu, the second diagonalizes θ. Thus no simultaneous
diagonalization of the forms is being imposed. -/
structure Frame (q : Level v ψ χ s) (x : X) (H : ι → ℝ) (T G : ℝ) where
  gradH : ι → ℝ
  curvH : ι → ℝ
  gradTheta : ι → ℝ
  curvTheta : ι → ℝ
  positive : ∀ i, 0 ≤ gradH i
  curvH_le : ∀ i, |curvH i| ≤ T
  curvTheta_le : ∀ i, |curvTheta i| ≤ T
  gradTheta_le : ∀ i, |gradTheta i| ≤ G
  radial_eq : radial q x = wFactor ι * pair H gradH
  trace_eq : trace q x = zFactor ι * ∑ i, H i
  mixed_eq : mixed q x = wFactor ι * pair H curvH
  gc_eq : gradientCurvature q x = wFactor ι * pair curvTheta gradTheta
  square_eq : curvatureSquare q x = wFactor ι * pair curvTheta curvTheta
  g_eq : gradientTrace q x = zFactor ι * ∑ i, gradTheta i
  t_eq : curvatureTrace q x = zFactor ι * ∑ i, curvTheta i

/-- Four entrywise estimates yield all seven unweighted wedge bounds. -/
theorem Frame.wedges {H : ι → ℝ} (p : Frame q x H T G)
    (hH : ∀ i, 0 ≤ H i) (ht : 0 ≤ T) (hg : 0 ≤ G) :
    WedgeBounds q x (frameConstant ι) T G := by
  let n : ℝ := Fintype.card ι
  have hw : 0 ≤ wFactor ι := Nat.cast_nonneg _
  have hz : 1 ≤ zFactor ι := by
    unfold zFactor
    exact_mod_cast (show 1 ≤ Nat.factorial (Fintype.card ι - 1) from Nat.factorial_pos _)
  have hz' : 0 ≤ zFactor ι := zero_le_one.trans hz
  have h₁ : wFactor ι * n ≤ frameConstant ι :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : wFactor ι * n ^ 2 ≤ frameConstant ι :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₃ : zFactor ι * n ≤ frameConstant ι :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hsum : 0 ≤ ∑ i, H i := Finset.sum_nonneg (fun i _ => hH i)
  have ht' : ∑ i, H i ≤ trace q x := p.trace_eq.symm ▸ le_mul_of_one_le_left hsum hz
  have htrace {b : ι → ℝ} {t : ℝ} (h : ∀ i, |b i| ≤ t) (ht : 0 ≤ t) :
      |zFactor ι * ∑ i, b i| ≤ frameConstant ι * t := by
    rw [abs_mul, abs_of_nonneg hz']
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (sum_abs_bound h)) hz').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ ht
  constructor
  · rw [p.radial_eq]
    exact mul_nonneg hw (pair_nonneg hH p.positive)
  · exact hsum.trans ht'
  · rw [p.mixed_eq, abs_mul, abs_of_nonneg hw]
    have h := pair_bound (a := H) p.curvH_le
    simp_rw [abs_of_nonneg (hH _)] at h
    refine (mul_le_mul_of_nonneg_left h hw).trans ?_
    rw [mul_assoc n, ← mul_assoc]
    exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left ht' ht) (mul_nonneg ht hsum)
      (zero_le_one.trans (one_le_frameConstant _))
  · rw [p.gc_eq, abs_mul, abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left (pair_bound₂ p.curvTheta_le p.gradTheta_le hg) hw).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (mul_nonneg hg ht)
  · rw [p.square_eq, abs_mul, abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left (pair_bound₂ p.curvTheta_le p.curvTheta_le ht) hw).trans ?_
    rw [← mul_assoc, ← sq T]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg T)
  · rw [p.g_eq]
    exact htrace p.gradTheta_le hg
  · rw [p.t_eq]
    exact htrace p.curvTheta_le ht

/-- Spectral version of the level estimate. The same diagonalization used
in the rank test gives nonnegativity and the density normalization. -/
theorem Evaluation.bounds_of_frames {H : X → ι → ℝ} {L : ℝ}
    (e : Evaluation q) (h : CutoffBounds χ L) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (hH : ∀ x i, 0 ≤ H x i)
    (hb : ∀ x, q.bulk x = wFactor ι * Trace.wedgeCoefficient (H x))
    (hloc : ∀ x ∈ band ψ s, ∃ T G : ℝ, 0 ≤ T ∧ 0 ≤ G ∧
      T ≤ C * Real.exp (-μ * s) ∧ G ≤ C * Real.exp s ∧ Nonempty (Frame q x (H x) T G)) :
    q.Bounds (Growth.density ∘ H) (B (L * frameConstant ι) C) μ := by
  apply e.bounds h (one_le_frameConstant ι) hC hμ hs
  · intro x
    rw [hb]
    exact mul_nonneg (Nat.cast_nonneg _) (pair_nonneg (hH x) (hH x))
  · intro x
    rw [hb]
    rfl
  · intro x hx
    obtain ⟨T, G, ht, hg, ht', hg', ⟨p⟩⟩ := hloc x hx
    exact ⟨T, G, ht, hg, ht', hg', p.wedges (hH x) ht hg⟩

/-- The level hypothesis used in the growth criterion. The cutoff constant
is chosen before the level and the local frames may depend on both `x` and `s`. -/
theorem levels_of_frames {H : X → ι → ℝ}
    (hχ : Mass.Cutoff χ) (hc : ContDiff ℝ ∞ χ) (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hH : ∀ x i, 0 ≤ H x i)
    (hloc : ∀ᶠ s : ℝ in atTop, ∃ q : Level v ψ χ s, Evaluation q ∧
      (∀ x, q.bulk x = wFactor ι * Trace.wedgeCoefficient (H x)) ∧
      ∀ x ∈ band ψ s, ∃ T G : ℝ, 0 ≤ T ∧ 0 ≤ G ∧
        T ≤ C * Real.exp (-μ * s) ∧ G ≤ C * Real.exp s ∧ Nonempty (Frame q x (H x) T G)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ s in atTop, ∃ q : Level v ψ χ s,
      q.Bounds (Growth.density ∘ H) a μ := by
  obtain ⟨L, h⟩ := cutoff_bounds hχ hc
  refine ⟨B (L * frameConstant ι) C, B_nonneg (mul_nonneg (zero_le_one.trans h.one_le)
    (zero_le_one.trans (one_le_frameConstant _))) hC, ?_⟩
  filter_upwards [hloc, eventually_ge_atTop 0] with s hqs hs
  obtain ⟨q, e, hb, hp⟩ := hqs
  exact ⟨q, e.bounds_of_frames h hC hμ hs hH hb hp⟩

end Frames

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : X} {J r : ℝ}

/-- Absorb a common change-of-coordinate factor in the coefficient constant.
The quadratic terms explain the square on the right. -/
theorem WedgeBounds.unscale {d : ℝ} (w : WedgeBounds q x J (d * T) (d * G))
    (hd : 1 ≤ d) (hJ : 0 ≤ J) (ht : 0 ≤ T) (hg : 0 ≤ G) :
    WedgeBounds q x (J * d ^ 2) T G := by
  have h : J * d ≤ J * d ^ 2 := mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (d - 1)]) hJ
  refine ⟨w.radial_nonneg, w.trace_nonneg, w.mixed_le.trans ?_,
    w.gradient_curvature_le.trans_eq (by ring), w.curvature_square_le.trans_eq (by ring),
    w.gradient_trace_le.trans ?_, w.curvature_trace_le.trans ?_⟩
  · rw [mul_assoc d, ← mul_assoc J]
    exact mul_le_mul_of_nonneg_right h (mul_nonneg ht w.trace_nonneg)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hg
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h ht

/-- Coordinate cost for evaluating two-forms on the pair (v, iv). -/
def axisFactor (r : ℝ) := max 1 (max (r ^ 2) (2 * r ^ 2 / (4 * Real.pi)))

theorem one_le_axisFactor (r : ℝ) : 1 ≤ axisFactor r := le_max_left _ _

/-- The real coefficient of θ on the complex line of v. -/
def thetaEntry (θ : E [⋀^Fin 2]→L[ℝ] ℂ) (v : E) := (θ ![v, Complex.I • v]).re

/-- The diagonal coefficient of dψ ∧ dᶜψ for the normalization in §2. -/
def gradEntry (g : E →L[ℝ] ℝ) (v : E) :=
  ((g v) ^ 2 + (g (Complex.I • v)) ^ 2) / (4 * Real.pi)

/-- Evaluate the alternating product using dᶜψ(v) = −dψ(iv)/(4π). -/
theorem gradEntry_eq (g : E →L[ℝ] ℝ) (y : E) :
    let dc := fun z : E => -g (Complex.I • z) / (4 * Real.pi)
    g y * dc (Complex.I • y) - g (Complex.I • y) * dc y = gradEntry g y := by
  simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg, neg_neg, gradEntry]
  ring

theorem thetaEntry_le (θ : E [⋀^Fin 2]→L[ℝ] ℂ) {y : E} (hy : ‖y‖ ≤ r) :
    |thetaEntry θ y| ≤ axisFactor r * ‖θ‖ := by
  refine (Complex.abs_re_le_norm _).trans ((θ.le_opNorm _).trans ?_)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_smul, Complex.norm_I, one_mul]
  rw [mul_comm ‖θ‖, ← sq]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg y) hy 2).trans
    ((le_max_left _ _).trans (le_max_right _ _))) (norm_nonneg _)

theorem gradEntry_nonneg (g : E →L[ℝ] ℝ) (y : E) : 0 ≤ gradEntry g y := by
  unfold gradEntry
  positivity

theorem gradEntry_le (g : E →L[ℝ] ℝ) {y : E} (hy : ‖y‖ ≤ r) :
    |gradEntry g y| ≤ axisFactor r * ‖g‖ ^ 2 := by
  have h (v : E) (hv : ‖v‖ ≤ r) : (g v) ^ 2 ≤ (‖g‖ * r) ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((g.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) 2
  rw [abs_of_nonneg (gradEntry_nonneg g y)]
  refine (div_le_div_of_nonneg_right
    (add_le_add (h y hy) (h (Complex.I • y) (by simpa [norm_smul] using hy)))
    (by positivity : 0 ≤ 4 * Real.pi)).trans ?_
  calc
    _ = 2 * r ^ 2 / (4 * Real.pi) * ‖g‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (sq_nonneg _)

/-- The top coefficients in two unitary frames written in one coordinate
chart. The vectors need only have a common norm bound in that chart.
Here g is the actual real differential and θ the alternating curvature form. -/
structure Axes (q : Level v ψ χ s) (x : X) (H : ι → ℝ)
    (θ : E [⋀^Fin 2]→L[ℝ] ℂ) (g : E →L[ℝ] ℝ) (r : ℝ) where
  h : ι → E
  t : ι → E
  bound_h : ∀ i, ‖h i‖ ≤ r
  bound_t : ∀ i, ‖t i‖ ≤ r
  radial_eq : radial q x = wFactor ι * pair H (gradEntry g ∘ h)
  trace_eq : trace q x = zFactor ι * ∑ i, H i
  mixed_eq : mixed q x = wFactor ι * pair H (thetaEntry θ ∘ h)
  gc_eq : gradientCurvature q x =
    wFactor ι * pair (thetaEntry θ ∘ t) (gradEntry g ∘ t)
  square_eq : curvatureSquare q x =
    wFactor ι * pair (thetaEntry θ ∘ t) (thetaEntry θ ∘ t)
  g_eq : gradientTrace q x = zFactor ι * ∑ i, gradEntry g (t i)
  t_eq : curvatureTrace q x = zFactor ι * ∑ i, thetaEntry θ (t i)

variable {H : ι → ℝ} {θ : E [⋀^Fin 2]→L[ℝ] ℂ} {g : E →L[ℝ] ℝ}

def Axes.frame (a : Axes q x H θ g r) :
    Frame q x H (axisFactor r * ‖θ‖) (axisFactor r * ‖g‖ ^ 2) where
  gradH := gradEntry g ∘ a.h
  curvH := thetaEntry θ ∘ a.h
  gradTheta := gradEntry g ∘ a.t
  curvTheta := thetaEntry θ ∘ a.t
  positive _ := gradEntry_nonneg _ _
  curvH_le i := thetaEntry_le _ (a.bound_h i)
  curvTheta_le i := thetaEntry_le _ (a.bound_t i)
  gradTheta_le i := gradEntry_le _ (a.bound_t i)
  radial_eq := a.radial_eq
  trace_eq := a.trace_eq
  mixed_eq := a.mixed_eq
  gc_eq := a.gc_eq
  square_eq := a.square_eq
  g_eq := a.g_eq
  t_eq := a.t_eq

/-- The pointwise hypotheses expressed directly with the two coordinate
norms of (4.11). No estimates on wedge products are required. -/
theorem Axes.wedges (a : Axes q x H θ g r) (hH : ∀ i, 0 ≤ H i) :
    WedgeBounds q x (frameConstant ι * axisFactor r ^ 2) ‖θ‖ (‖g‖ ^ 2) := by
  have hd := zero_le_one.trans (one_le_axisFactor r)
  exact (a.frame.wedges hH (by positivity) (by positivity)).unscale (one_le_axisFactor r)
    (zero_le_one.trans (one_le_frameConstant ι)) (norm_nonneg _) (sq_nonneg _)

theorem Axes.atPoint {L : ℝ} (a : Axes q x H θ g r) (hH : ∀ i, 0 ≤ H i)
    (e : Evaluation q) (h : CutoffBounds χ L) :
    AtPoint q x (L * (frameConstant ι * axisFactor r ^ 2)) ‖θ‖ (‖g‖ ^ 2) :=
  (a.wedges hH).atPoint e h (one_le_mul_of_one_le_of_one_le (one_le_frameConstant _)
    (one_le_pow₀ (one_le_axisFactor _)))

/-- Starting from coordinate estimates on the band, derive the exact
eventual assertion used in `Assembly.ChartEstimates.levels`. The two
operators may come from different coordinate charts at different points. -/
theorem levels_of_axes {H : X → ι → ℝ}
    (hχ : Mass.Cutoff χ) (hc : ContDiff ℝ ∞ χ) (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hH : ∀ x i, 0 ≤ H x i)
    (hloc : ∀ᶠ s : ℝ in atTop, ∃ q : Level v ψ χ s, Evaluation q ∧
      (∀ x, q.bulk x = wFactor ι * Trace.wedgeCoefficient (H x)) ∧
      ∀ x ∈ band ψ s, ∃ (θ : E [⋀^Fin 2]→L[ℝ] ℂ) (g : E →L[ℝ] ℝ),
        ‖θ‖ ≤ C * Real.exp (-μ * s) ∧ ‖g‖ ^ 2 ≤ C * Real.exp s ∧
        Nonempty (Axes q x (H x) θ g r)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ s in atTop, ∃ q : Level v ψ χ s,
      q.Bounds (Growth.density ∘ H) a μ := by
  have hd := zero_le_one.trans (one_le_axisFactor r)
  apply levels_of_frames hχ hc (mul_nonneg hd hC) hμ hH
  filter_upwards [hloc] with s hqs
  obtain ⟨q, e, hb, hp⟩ := hqs
  refine ⟨q, e, hb, fun x hx => ?_⟩
  obtain ⟨θ, g, ht, hg, ⟨a⟩⟩ := hp x hx
  refine ⟨axisFactor r * ‖θ‖, axisFactor r * ‖g‖ ^ 2, by positivity, by positivity,
    ?_, ?_, ⟨a.frame⟩⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hd
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hg hd

end Coordinates

end DivisorNeighborhoods.Coefficients
