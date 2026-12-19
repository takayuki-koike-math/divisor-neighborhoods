module

public import Bridges.TraceConclusionV7
public import Bridges.BoundaryTrace
public import Bridges.Operations

/-!
# The boundary term in Lemmas 2.2 and 2.3

Use the outward conormal dr for a regular sublevel r < 0. The first
derivative of a function vanishing at the boundary is proportional to dr.
Differentiating along the level gives the corresponding tangential Levi
form identity. Together these give the square of the normal multiplier.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Kahler Exterior Coefficients Boundary Forms Set Filter MeasureTheory
open scoped DirectSum Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000


section BoundaryJet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {r f : E → ℝ} {x : E}

/-- A C¹ function zero on a regular level has zero derivative in all
tangent directions. The submersion coordinates flatten the level. -/
private theorem tangent_zero (ho : IsOpen U) (hr : ContDiffOn ℝ ∞ r U)
    (hx : x ∈ U) (hz : r x = 0) (hg : fderiv ℝ r x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (h : ∀ᶠ y in 𝓝 x, r y = 0 → f y = 0)
    (v : E) (hv : fderiv ℝ r x v = 0) : fderiv ℝ f x v = 0 := by
  have hsur : Function.Surjective (fderiv ℝ r x) := by
    obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ r x w ≠ 0 := by
      by_contra! H
      exact hg (ContinuousLinearMap.ext H)
    exact fun t => ⟨(t / fderiv ℝ r x w) • w,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]⟩
  obtain ⟨e,he,_,he0,hfst,hs,hi⟩ := ANNS.SubmersionCoordinates.exists_normalForm ho hr hx hsur
  have he' := (hs.contDiffAt (e.open_source.mem_nhds he)).differentiableAt (by simp)
  have hi' := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source he))).differentiableAt (by simp)
  have hdf := (he'.hasFDerivAt.fst.congr_of_eventuallyEq (f₁ := r)
    (Eventually.of_forall fun y => by simp [hfst,hz])).fderiv
  rw [hdf] at hv
  have hp := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk he'.hasFDerivAt.snd
  have hpx : (0,(e x).2) = e x := by rw [he0]; rfl
  have hpy := hi'.hasFDerivAt
  rw [← hpx] at hpy
  have hpz := hpy.comp x hp
  have heq : e.symm (0,(e x).2) = x := by rw [hpx,e.left_inv he]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (e.symm (0,(e x).2)) := by rw [heq]; exact hf.hasFDerivAt
  have hzero := (hf'.comp x hpz).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (by
    have ht := hpz.continuousAt.tendsto
    simp only [Function.comp_apply,heq] at ht
    have hm := hp.continuousAt.tendsto
    filter_upwards [ht.eventually h,hm.eventually (e.open_target.eventually_mem
        (show (0,(e x).2) ∈ e.target from by rw [hpx]; exact e.map_source he))] with y hy hy'
    exact (hy (by have H := hfst (e.symm (0,(e y).2)); rw [e.right_inv hy',hz,sub_zero] at H
                  exact H.symm)).symm)
  have hyy := (hi'.hasFDerivAt.comp x he'.hasFDerivAt).congr_of_eventuallyEq (f₁ := id)
    ((e.open_source.eventually_mem he).mono fun _ hy => (e.left_inv hy).symm)
  have hq := congrArg (fun a : E →L[ℝ] E => a v) hyy.fderiv
  have hq' := congrArg (fun a : E →L[ℝ] ℝ => a v) hzero.fderiv
  simp only [fderiv_id,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] at hq
  simp only [fderiv_const_apply,zero_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply] at hq'
  change (fderiv ℝ e x v).1 = 0 at hv
  have he' : (0,(fderiv ℝ e x v).2) = fderiv ℝ e x v := by rw [← hv]
  change 0 = fderiv ℝ f x (fderiv ℝ e.symm (0,(e x).2) (0,(fderiv ℝ e x v).2)) at hq'
  rw [hpx,he',← hq] at hq'
  exact hq'.symm

/-- Along the regular boundary, write df = a dr and differentiate this
identity only in tangent directions. The derivative of a drops out. -/
theorem dirichlet_boundary_jet (ho : IsOpen U) (hr : ContDiffOn ℝ ∞ r U)
    (hx : x ∈ U) (hz : r x = 0) (hg : fderiv ℝ r x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) (h : ∀ᶠ y in 𝓝 x, r y = 0 → f y = 0) :
    ∃ a : ℝ, fderiv ℝ f x = a • fderiv ℝ r x ∧
      ∀ v, fderiv ℝ r x v = 0 → fderiv ℝ (fderiv ℝ f) x v v =
        a * fderiv ℝ (fderiv ℝ r) x v v := by
  obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ r x w ≠ 0 := by
    by_contra! H
    exact hg (ContinuousLinearMap.ext H)
  have dr := ((hr.contDiffAt (ho.mem_nhds hx)).fderiv_right (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have df := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let a := fun y => fderiv ℝ f y w / fderiv ℝ r y w
  have dw := dr.clm_apply (differentiableAt_const w)
  have da : DifferentiableAt ℝ a x := by
    have hp := df.clm_apply (differentiableAt_const w)
    have hd := hp.mul (dw.inv hw)
    simp only [a,div_eq_mul_inv]
    exact hd
  have he : ∀ᶠ y in 𝓝 x, r y = 0 → fderiv ℝ f y = a y • fderiv ℝ r y := by
    filter_upwards [ho.eventually_mem hx,hf.eventually (by simp),eventually_eventually_nhds.mpr h,
      dw.continuousAt.eventually_ne hw] with y hy hfy hh hwy
    intro h0
    have hg' : fderiv ℝ r y ≠ 0 := fun h' => hwy (congrArg (fun t : E →L[ℝ] ℝ => t w) h')
    ext v
    have ht := tangent_zero ho hr hy h0 hg' (hfy.differentiableAt (by simp)) hh
      (v - (fderiv ℝ r y v / fderiv ℝ r y w) • w)
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hwy,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at ht
    rw [ht,smul_apply,smul_eq_mul]
    unfold a
    ring
  refine ⟨a x,he.self_of_nhds hz,?_⟩
  intro v hv
  have d := (df.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).sub
    (da.hasFDerivAt.mul (dr.hasFDerivAt.clm_apply (hasFDerivAt_const v x)))
  have ht := tangent_zero ho hr hx hz hg d.differentiableAt (by
    filter_upwards [he] with y hy
    intro h0
    simp [hy h0]) v hv
  rw [d.fderiv] at ht
  simpa [hv,sub_eq_zero] using ht


variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private theorem theta_zero_boundary (ho : IsOpen U) (hr : ContDiffOn ℝ ∞ r U)
    (hx : x ∈ U) (hz : r x = 0) (hg : fderiv ℝ r x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) (h : ∀ᶠ y in 𝓝 x, r y = 0 → f y = 0) :
    ∃ a : ℝ, fderiv ℝ f x = a • fderiv ℝ r x ∧
      ∀ v, ComplexTangent (fderiv ℝ r x) v → thetaEntry (Connection.ddc f x) v =
        a * thetaEntry (Connection.ddc r x) v := by
  obtain ⟨a,ha,ht⟩ := dirichlet_boundary_jet ho hr hx hz hg hf h
  refine ⟨a,ha,fun v hv => ?_⟩
  have hr' : ContDiffAt ℝ 2 r x := (hr.contDiffAt (ho.mem_nhds hx)).of_le (by simp)
  rw [thetaEntry,thetaEntry,ddc_eval hf,ddc_eval hr',Complex.ofReal_re,Complex.ofReal_re]
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,map_neg,ht _ hv.1,ht _ hv.2]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

/-- On a boundary chart use dr as outward conormal. Wedging on the left
by dr reads the oriented boundary density relative to the Kähler
volume. The common positive divisor (n−2)! is left out on both sides. -/
def outwardForm (r f : E → ℝ) (x : E) : Total E :=
  put (first (fderiv ℝ r x)) * put (Connection.dc f x) *
    (put (Connection.ddc f x) * put (omega b) ^ (Fintype.card ι - 2))

/-- Boundary sign in Lemma 2.2. Only the Levi form along the complex
tangent space has to be semipositive. No sign on the normal derivative
of the solution is needed. -/
theorem dirichlet_boundary_sign (hn : 2 ≤ Fintype.card ι)
    (ho : IsOpen U) (hr : ContDiffOn ℝ ∞ r U)
    (hx : x ∈ U) (hz : r x = 0) (hg : fderiv ℝ r x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) (h : ∀ᶠ y in 𝓝 x, r y = 0 → f y = 0)
    (hlevi : ∀ v, ComplexTangent (fderiv ℝ r x) v → 0 ≤ thetaEntry (Connection.ddc r x) v) :
    ∃ a c : ℝ, 0 ≤ c ∧ outwardForm b r f x = ((a ^ 2 * c : ℝ) : ℂ) • vol b ∧
      outwardForm b r r x = (c : ℂ) • vol b := by
  obtain ⟨a,ha,ht⟩ := theta_zero_boundary ho hr hx hz hg hf h
  obtain ⟨N⟩ := NormalAxis.exists_axis b hn hg
  have hs : 0 ≤ N.tangentTrace (Connection.ddc r x) :=
    Finset.sum_nonneg fun _ hj => hlevi _ (N.tangent_axis (Finset.mem_erase.mp hj).1)
  have htrace : N.tangentTrace (Connection.ddc f x) =
      a * N.tangentTrace (Connection.ddc r x) := by
    rw [NormalAxis.tangentTrace,NormalAxis.tangentTrace,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hj => ht _ (N.tangent_axis (Finset.mem_erase.mp hj).1)
  refine ⟨a,_,mul_nonneg N.factor_pos.le hs,?_,?_⟩
  · rw [outwardForm,dc_as_comp,Function.comp_apply,ha,dc_smul,map_smul]
    have haux {R : Type} [Ring R] [Algebra ℂ R] (z w v : R) (c : ℂ) : z * (c • w) * v = c • (z * w * v) := by
      rw [mul_smul_comm,smul_mul_assoc]
    erw [haux (R := Total E),put_mul]
    change (a : ℂ) • (put (radialForm _) * _) = _
    rw [N.trace_identity hn (ddc_real hf),htrace,smul_smul]
    congr 1
    push_cast
    ring
  · rw [outwardForm,dc_as_comp,Function.comp_apply,put_mul]
    exact N.trace_identity hn (ddc_real ((hr.contDiffAt (ho.mem_nhds hx)).of_le (by simp)))

end BoundaryJet

section Integration
variable {A : Type*} [Ring A] (D : Calculus A) (u φ B : A)

/-- The three applications of Stokes use a closed background B, graded
commutation, and vanishing boundary values for u. The last two integrals
vanish because their primitives have a factor u on the boundary. -/
structure DirichletStokes (I : A →+ ℝ) : Prop where
  closed : D.d B = 0
  closedC : D.dc B = 0
  even_u : D.parity u = u
  even_φ : D.parity φ = φ
  cross : D.dc u * D.d φ = -(D.d φ * D.dc u)
  commute : D.ddc u * D.ddc φ = D.ddc φ * D.ddc u
  zero : ∀ w, I (D.d (u * w)) = 0
  zeroC : ∀ w, I (D.dc (u * w)) = 0

variable {D u φ B} {I : A →+ ℝ}

/-- Unweighted Stokes primitive in the smooth case of Lemma 2.2. -/
theorem dirichlet_primitive (hc : D.d B = 0) (u : A) :
    D.d (D.dc u * (D.ddc u * B)) = D.ddc u * (D.ddc u * B) := by
  rw [D.d_mul,D.d_mul,D.d_ddc,hc,zero_mul,mul_zero,zero_add,mul_zero,add_zero]
  rfl

/-- The weighted integration by parts preceding the end of Lemma 2.3.
The primitive u dᶜu is one half of dᶜ(u²). -/
theorem weighted_dirichlet_stokes (s : DirichletStokes D u φ B I) :
    I (φ * (D.ddc u * (D.ddc u * B))) =
      I (D.d (φ * (D.dc u * (D.ddc u * B)))) -
        I (D.d u * (D.dc u * (D.ddc φ * B))) := by
  have h₁ := s.zeroC (D.d φ * (D.ddc u * B))
  rw [D.dc_mul,s.even_u,D.dc_mul,D.dc_mul,D.dc_ddc,s.closedC,mul_zero,zero_mul,zero_add,
    mul_zero,add_zero,D.anti,neg_mul,mul_neg,← mul_assoc (D.dc u),s.cross,neg_mul,
    map_add,map_neg,map_neg] at h₁
  have h₂ := s.zero (D.dc u * (D.ddc φ * B))
  rw [D.d_mul,s.even_u,D.d_mul,D.d_mul,D.d_ddc,s.closed,mul_zero,zero_mul,zero_add,
    mul_zero,add_zero,map_add] at h₂
  change I _ + I (u * (D.ddc u * (D.ddc φ * B))) = 0 at h₂
  rw [← mul_assoc (D.ddc u),s.commute,mul_assoc (D.ddc φ)] at h₂
  rw [D.d_mul,s.even_φ,dirichlet_primitive s.closed,map_add,← mul_assoc (D.d φ)]
  unfold Calculus.ddc at *
  linarith

end Integration

section BoundaryIntegral

open ANNS.ChapterIII ComplexTangent ComplexGeometry

/-- The coefficient of the boundary form read by an outward conormal
in one holomorphic coordinate chart. The surface measure absorbs the
positive change of volume and the factor 1/(n−2)!. -/
def BoundaryDensity (n : ℕ) (c : ℝ) : Prop :=
  ∃ (U : Set (H n)) (r f : H n → ℝ) (x : H n) (b : H n ≃ₗ[ℂ] (Fin n → ℂ)),
    IsOpen U ∧ ContDiffOn ℝ ∞ r U ∧ x ∈ U ∧ r x = 0 ∧ fderiv ℝ r x ≠ 0 ∧
      ContDiffAt ℝ 2 f x ∧ (∀ᶠ y in 𝓝 x, r y = 0 → f y = 0) ∧
      (∀ v, ComplexTangent (fderiv ℝ r x) v → 0 ≤ thetaEntry (Connection.ddc r x) v) ∧
      outwardForm b r f x = (c : ℂ) • vol b

theorem BoundaryDensity.nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (h : BoundaryDensity n c) :
    0 ≤ c := by
  obtain ⟨U,r,f,x,b,ho,hr,hx,hz,hg,hf,he,hl,hc⟩ := h
  obtain ⟨a,d,hd,h₁,_⟩ := dirichlet_boundary_sign b (by simpa using hn) ho hr hx hz hg hf he hl
  have cancel {R : Type} [AddCommGroup R] [Module ℂ R] (v : R) (hv : v ≠ 0)
      (a b : ℂ) (he : a • v = b • v) : a = b :=
    smul_left_injective ℂ hv he
  have hcd := cancel (vol b) (volume_ne b) (c : ℂ) ((a ^ 2 * d : ℝ) : ℂ) (hc.symm.trans h₁)
  rw [Complex.ofReal_inj.mp hcd]
  exact mul_nonneg (sq_nonneg a) hd

/-- Stokes with and without the partition weight on each smooth Uₖ.
The data specify the boundary chart coefficients, without a sign
assumption on either integral. -/
structure SmoothDirichlet (n : ℕ) (unweighted weighted error : ℝ) where
  A : Type
  [ring : Ring A]
  D : Calculus A
  u : A
  φ : A
  B : A
  I : A →+ ℝ
  rules : DirichletStokes D u φ B I
  quadratic : unweighted = I (D.ddc u * (D.ddc u * B))
  quadratic_weight : weighted = I (φ * (D.ddc u * (D.ddc u * B)))
  remainder : error = I (D.d u * (D.dc u * (D.ddc φ * B)))
  Y : Type
  [meas : MeasurableSpace Y]
  σ : Measure Y
  density : Y → ℝ
  weight : Y → ℝ
  weight_nonneg : ∀ᵐ y ∂σ, 0 ≤ weight y
  chart : ∀ᵐ y ∂σ, BoundaryDensity n (density y)
  stokes : I (D.d (D.dc u * (D.ddc u * B))) = ∫ y, density y ∂σ
  stokes_weight : I (D.d (φ * (D.dc u * (D.ddc u * B)))) =
    ∫ y, weight y * density y ∂σ

theorem SmoothDirichlet.estimates {n : ℕ} (hn : 2 ≤ n) {a c e : ℝ}
    (s : SmoothDirichlet n a c e) : 0 ≤ a ∧ ∃ b : ℝ, 0 ≤ b ∧ c = b - e := by
  let := s.ring
  let := s.meas
  have hd : ∀ᵐ y ∂s.σ, 0 ≤ s.density y := s.chart.mono fun _ h => h.nonneg hn
  constructor
  · rw [s.quadratic,← dirichlet_primitive s.rules.closed,s.stokes]
    exact integral_nonneg_of_ae hd
  · refine ⟨∫ y, s.weight y * s.density y ∂s.σ,?_,?_⟩
    · apply integral_nonneg_of_ae
      filter_upwards [hd,s.weight_nonneg] with y hy hw
      exact mul_nonneg hw hy
    · exact s.quadratic_weight.trans ((weighted_dirichlet_stokes s.rules).trans
        (congrArg₂ (· - ·) s.stokes_weight s.remainder.symm))

/-- Equation (2.4) in the smooth case. F is Δu and t is the contraction
of the Hessian A. The normalization Δu = 4π t A is (2.1). -/
theorem equation_2_4 {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} (hn : 2 ≤ n)
    (t : E →ₗ[ℝ] F) (A : E) (rhs : F) (hl : rhs = (4 * Real.pi) • t A)
    {c e : ℝ} (s : SmoothDirichlet n (square t A) c e) :
    ‖A‖ ^ 2 ≤ 1 / (4 * Real.pi) ^ 2 * ‖rhs‖ ^ 2 := by
  have h : 0 ≤ ‖t A‖ ^ 2 - ‖A‖ ^ 2 := (s.estimates hn).1
  have hπ : 0 < 4 * Real.pi := by positivity
  rw [hl,norm_smul,Real.norm_eq_abs,abs_of_pos hπ,mul_pow (4 * Real.pi) ‖t A‖,← mul_assoc,
    one_div,inv_mul_cancel₀ (pow_ne_zero _ hπ.ne'),one_mul]
  exact sub_nonneg.mp h

end BoundaryIntegral

section Local
variable {X E V D : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup D] [Module ℝ D]

/-- Every compactly supported test belongs to the exhausting domains
for all sufficiently large k, as used after (2.6). -/
theorem tests_eventually_inside {s : ℕ → Set X} (hs : ∀ k, IsOpen (s k))
    (hm : Monotone s) {K : Set X} (hk : IsCompact K) (hi : K ⊆ ⋃ k, s k) :
    ∀ᶠ k in atTop, K ⊆ s k := by
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover s hs hi
  filter_upwards [eventually_ge_atTop (t.sup id)] with k hk'
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hj',hy⟩ := mem_iUnion.mp hj
  exact hm (le_trans (Finset.le_sup (f := id) hj') hk') hy

/-- The density used to prove (2.6). A dense family of Dirichlet tests
on U is viewed in its energy space V. A test supported in Uₖ belongs
to the zero-extended subspace from Uₖ. -/
theorem dense_dirichlet_exhaustion {s : ℕ → Set X} (hs : ∀ k, IsOpen (s k))
    (hm : Monotone s) (S : ℕ → Submodule ℝ V) {J : Type*}
    (grad : J → V) (hd : DenseRange grad) (K : J → Set X)
    (hk : ∀ j, IsCompact (K j) ∧ K j ⊆ ⋃ k, s k)
    (he : ∀ j k, K j ⊆ s k → grad j ∈ S k) :
    Dense (⋃ k, (S k : Set V)) := by
  apply Dense.mono _ hd
  rintro _ ⟨j,rfl⟩
  obtain ⟨k,hk⟩ := (tests_eventually_inside hs hm (hk j).1 (hk j).2).exists
  exact mem_iUnion.mpr ⟨k,he j k hk⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- Local data from smooth zero-boundary solutions on Uₖ. The only
smooth-case identities needed here are Stokes, the quadratic formula
(2.2), the realization of the error term, and the trace and test
identities. Both sign estimates follow from boundary pseudoconvexity. -/
def LocalDirichlet.of_boundary {n : ℕ} (hn : 2 ≤ n)
    (t : E →ₗ[ℝ] Lp ℝ 2 μ) (w : E →ₗ[ℝ] E) (p : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (loc : E →ₗ[ℝ] D) (H : D) (B : ℝ)
    (s : ℕ → Set X) (hs : ∀ k, IsOpen (s k)) (hmono : Monotone s)
    (rhs : Lp ℝ 2 μ) (hf : rhs ∈ zeroExtensions μ (⋃ k, s k))
    (S : ℕ → Submodule ℝ V) (hS : Monotone S)
    (hd : Dense (⋃ k, (S k : Set V))) (hc : ∀ k, CompleteSpace (S k))
    (u : V) (load : V →L[ℝ] ℝ) (hu : ∀ z, ⟪u,z⟫_ℝ = -load z)
    (test : Set E) (K : E → Set X) (hk : ∀ j ∈ test, IsCompact (K j) ∧ K j ⊆ ⋃ k, s k)
    (pairing : E → V →L[ℝ] ℝ)
    (hi : ∀ Z, (∀ j ∈ test, ⟪Z,j⟫_ℝ = pairing j u) → loc Z = H)
    (error : V →L[ℝ] V →L[ℝ] ℝ) (he : error u u = B)
    (smooth : ∀ k (v : S k), (∀ z : S k, ⟪v,z⟫_ℝ = -load (z : V)) →
      ∃ A : E, ⇑(t A) =ᵐ[μ] (s k).indicator rhs ∧
        Nonempty (SmoothDirichlet n (square t A) (‖p (t A)‖ ^ 2 - ‖w A‖ ^ 2) (error v v)) ∧
        ∀ j ∈ test, K j ⊆ s k → ⟪A,j⟫_ℝ = pairing j v) :
    LocalDirichlet V t w p loc H B :=
  LocalDirichlet.of_exhaustion t w p loc H B s (fun k => (hs k).measurableSet) hmono
    rhs hf S hS hd hc u load hu test pairing (fun k => {j | K j ⊆ s k})
    (fun j hj => tests_eventually_inside hs hmono (hk j hj).1 (hk j hj).2)
    hi error he (by
      intro k v hv
      obtain ⟨A,ht,⟨geo⟩,hpair⟩ := smooth k v hv
      obtain ⟨h₁,h₂⟩ := geo.estimates hn
      exact ⟨A,ht,h₁,h₂,hpair⟩)

end Local

end DivisorNeighborhoods.Trace
