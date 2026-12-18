module
public import Bridges.Assembly
public import Bridges.Patching
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
noncomputable section
open Set Filter Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff Bundle ComplexConjugate
namespace DivisorNeighborhoods.Gluing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Scale
variable {M : Type} [TopologicalSpace M]
variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {h : ContinuousMetric F V} {σ : ∀ y, V y}

/-- Rescale the actual Hermitian form on each fiber, in the original topology. -/
def scale (g : ContinuousMetric F V) (r : M → ℝ) (hc : Continuous r) (hp : ∀ y, 0 < r y) :
    ContinuousMetric F V where
  form x := {
    inner := fun v w => (r x : ℂ) * (g.form x).inner v w
    conj_inner_symm := by
      intro v w
      change conj ((r x : ℂ) * _) = _
      rw [map_mul, Complex.conj_ofReal, (g.form x).conj_inner_symm]
    re_inner_nonneg := by
      intro v
      change 0 ≤ ((r x : ℂ) * _).re
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg (hp x).le ((g.form x).re_inner_nonneg v)
    add_left := by
      intro v w u
      rw [(g.form x).add_left, mul_add]
    smul_left := by
      intro v w a
      change (r x : ℂ) * (g.form x).inner (a • v) w = _
      rw [(g.form x).smul_left, mul_left_comm]
    definite := by
      intro v hv
      exact (g.form x).definite v ((mul_eq_zero.mp hv).resolve_left
        (Complex.ofReal_ne_zero.mpr (hp x).ne'))
  }
  continuous_form :=
    (Complex.continuous_ofReal.comp (hc.comp
      (FiberBundle.continuous_proj (F × F) (V ×ᵇ V)))).mul g.continuous_form

omit [NormedSpace ℂ F] [VectorBundle ℂ F V] in
theorem scale_sq (g : ContinuousMetric F V) (r : M → ℝ) (hc : Continuous r)
    (hp : ∀ y, 0 < r y) (y : M) (v : V y) :
    (scale g r hc hp).metricNorm y v ^ 2 = r y * g.metricNorm y v ^ 2 := by
  rw [ContinuousMetric.metricNorm_sq, ContinuousMetric.metricNorm_sq]
  change ((r y : ℂ) * (g.form y).inner v v).re = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Scale

variable {M E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {W : J → Set M} {Y : Set M} {L : Flat.LineCocycle (E := E) W}
  {m q μ : ℕ} {D : Jet.DivisorData (E := E) Y m}

/-- A smooth partition on a closed neighborhood. Away from it the sum
is allowed to taper off, so the same formula implements the cutoff. -/
structure Partition (A : Assembly.Adapted L D q) where
  ρ : ↥A.active → M → ℝ
  smooth : ∀ k, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (ρ k)
  sub : ∀ k, tsupport (ρ k) ⊆ A.U k.val
  one : ∀ y ∈ Y, ∀ᶠ z in 𝓝 y, ∑ k, ρ k z = 1

omit [IsScalarTower ℝ ℂ E] in
theorem exists_partition [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ M] (hY : IsCompact Y) (A : Assembly.Adapted L D q) :
    Nonempty (Partition A) := by
  let U : ↥A.active → Set M := fun i => A.U i.val
  have hu : Y ⊆ ⋃ i, U i := by
    intro y hy
    obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (A.cover hy)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hyi⟩
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨T,hT,hy,hc⟩ := normal_exists_closure_subset (t := ⋃ i, U i) hY.isClosed
    (isOpen_iUnion fun i : ↥A.active => A.isOpen i.val) hu
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_closure
    U (fun i => A.isOpen i.val) hc
  refine ⟨⟨fun i => ρ i, fun i => (ρ i).contMDiff, hρ, ?_⟩⟩
  intro y hym
  filter_upwards [hT.mem_nhds (hy hym)] with z hz
  exact ρ.sum_finsupport' z (subset_closure hz) (Finset.subset_univ _)


variable {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {h : ContinuousMetric F V} {σ : ∀ y, V y}

/-- Input in the original frames of [D]. The unitary flat factor disappears
after taking the squared norm. There is no order-dependent metric here. -/
structure Presentation (D : Jet.DivisorData (E := E) Y m)
    (L : Flat.LineCocycle (E := E) W) (h : ContinuousMetric F V) (σ : ∀ y, V y) where
  w : J → M → ℂ
  hol : ∀ j, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (w j) (W j)
  ideal : ∀ j (y : Y) (hy : (y : M) ∈ W j), D.ideal y =
    Ideal.span {Ueda.Main.scalarPointGerm (W j) (L.isOpen j) (w j) (hol j) y hy}
  r : J → M → ℝ
  pos : ∀ j, ∀ x ∈ W j, 0 < r j x
  smooth : ∀ j, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ (r j) (W j)
  change : ∀ i j, ∀ x ∈ W i ∩ W j, r j x = r i x * ‖L.g i j x‖ ^ 2
  section_sq : ∀ j, ∀ x ∈ W j, h.metricNorm x (σ x) ^ 2 = r j x * ‖w j x‖ ^ 2

namespace Presentation
variable (P : Presentation D L h σ) (A : Assembly.Adapted L D q) (R : Partition A)
omit [NormedSpace ℂ F] [VectorBundle ℂ F V]

def coeff (i : Y) (x : M) := P.r (A.index i) x * ‖A.f i x‖ ^ 2

def equation (i : Y) (x : M) := P.w (A.index i) x / A.f i x

omit [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [FiberBundle F V] in
theorem coeff_pos {i : Y} {x : M} (hi : x ∈ A.U i) : 0 < P.coeff A i x :=
  mul_pos (P.pos _ x (A.sub i hi)) (pow_pos (norm_pos_iff.mpr (A.nz i x hi)) 2)

omit [NormedAddCommGroup F] [FiberBundle F V] in
theorem coeff_smooth {i : Y} {x : M} (hi : x ∈ A.U i) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (P.coeff A i) x := by
  have hr := (P.smooth (A.index i)).contMDiffAt ((L.isOpen _).mem_nhds (A.sub i hi))
  have hf := Patching.real_smooth ((A.hol i).contMDiffAt ((A.isOpen i).mem_nhds hi))
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (A.f i x) := contDiffAt_id.norm_sq ℂ
  exact hr.mul (hn.contMDiffAt.comp x hf)

/-- Logarithm of the global correction to the reference metric. -/
def correction (x : M) := ∑ k, R.ρ k x * (- Real.log (P.coeff A k.val x))

omit [NormedAddCommGroup F] [FiberBundle F V] in
theorem correction_smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (P.correction A R) := by
  intro x
  apply ContMDiffAt.sum
  intro k _
  by_cases hx : x ∈ tsupport (R.ρ k)
  · have hc := P.coeff_smooth A (R.sub k hx)
    have hl : ContDiffAt ℝ ∞ Real.log (P.coeff A k.val x) :=
      Real.contDiffAt_log.mpr (P.coeff_pos A (R.sub k hx)).ne'
    exact (R.smooth k x).mul (hl.contMDiffAt.comp x hc).neg
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show R.ρ k y = 0 from hy]

omit [NormedAddCommGroup F] [FiberBundle F V] in
theorem factor_smooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (fun x => Real.exp (P.correction A R x)) :=
  fun x => Real.contDiff_exp.contDiffAt.contMDiffAt.comp x (P.correction_smooth A R x)

def metric : ContinuousMetric F V :=
  scale h (fun x => Real.exp (P.correction A R x)) (P.factor_smooth A R).continuous
    (fun _ => Real.exp_pos _)

theorem metric_sq (x : M) (v : V x) : (P.metric A R).metricNorm x v ^ 2 =
    Real.exp (P.correction A R x) * h.metricNorm x v ^ 2 :=
  scale_sq _ _ _ _ _ _

theorem unchanged {x : M} (hx : ∀ k, x ∉ tsupport (R.ρ k)) (v : V x) :
    (P.metric A R).metricNorm x v ^ 2 = h.metricNorm x v ^ 2 := by
  have hz (k) : R.ρ k x = 0 := by
    by_contra he
    exact hx k (subset_closure he)
  rw [P.metric_sq]
  simp [correction, hz]

section Local
omit [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [FiberBundle F V]

theorem coeff_change {i j : Y} {x : M} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    P.coeff A j x = P.coeff A i x * ‖Patching.t A i j x‖ ^ 2 := by
  have hz := norm_ne_zero_iff.mpr (A.nz i x hi)
  unfold coeff Patching.t
  rw [P.change _ _ x ⟨A.sub i hi, A.sub j hj⟩, norm_div, norm_mul]
  field_simp

theorem section_coeff {i : Y} {x : M} (hi : x ∈ A.U i) :
    h.metricNorm x (σ x) ^ 2 = P.coeff A i x * ‖P.equation A i x‖ ^ 2 := by
  have hz := norm_ne_zero_iff.mpr (A.nz i x hi)
  rw [P.section_sq _ x (A.sub i hi), coeff, equation, norm_div]
  field_simp

/-- The single global correction gives exactly the local metric in
every adapted frame on the locus where the partition sums to one. -/
theorem patch {i : Y} {x : M} (hi : x ∈ A.U i) (hs : ∑ k, R.ρ k x = 1) :
    Real.exp (P.correction A R x) * P.coeff A i x = Patching.h A R.ρ i x := by
  have hp := P.coeff_pos A hi
  suffices P.correction A R x + Real.log (P.coeff A i x) =
      2 * (Weights.potential R.ρ (fun k => Patching.t A k.val i) x).re by
    rw [Patching.h, Weights.metricSq, ← this, Real.exp_add, Real.exp_log hp]
  unfold correction
  rw [Weights.potential_re, Finset.mul_sum]
  calc
    _ = ∑ k, (R.ρ k x * -Real.log (P.coeff A k.val x) +
        R.ρ k x * Real.log (P.coeff A i x)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : R.ρ k x = 0
      · simp [hk]
      have hx := R.sub k (subset_closure hk)
      have ht := norm_ne_zero_iff.mpr (Patching.t_ne A hx hi)
      rw [P.coeff_change A hx hi, Real.log_mul (P.coeff_pos A hx).ne' (pow_ne_zero _ ht),
        Real.log_pow]
      push_cast
      ring
end Local

theorem section_metric {i : Y} {x : M} (hi : x ∈ A.U i) (hs : ∑ k, R.ρ k x = 1) :
    (P.metric A R).metricNorm x (σ x) ^ 2 =
      Patching.h A R.ρ i x * ‖P.equation A i x‖ ^ 2 := by
  rw [P.metric_sq, P.section_coeff A hi, ← mul_assoc, P.patch A R hi hs]

end Presentation
end DivisorNeighborhoods.Gluing
