module

public import Bridges.TraceKahlerV7

/-!
# The logarithm current and (2.8)

Use Poincaré–Lelong for the local defining functions, with multiplicity.
The contribution of the smooth metric is obtained by two applications
of Stokes. A partition on the support of each test form gives (2.8).
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {I : Type} {U : I → Set X} {Y K : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (e : Equations Y L) (g : Reference L)

/-- Real.log gives the value zero at the poles. Their values are
irrelevant for integration against the ambient volume. -/
def metricLog (x : X) : ℝ := Real.log (g.radius cover e x ^ 2)

omit [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] in
theorem metricLog_frame {x : X} {i : I} (hx : x ∈ U i) (hy : x ∉ Y) :
    metricLog cover e g x = Real.log (‖e.w i x‖ ^ 2) - g.frameWeight i x := by
  have h : e.w i x ≠ 0 := mt (e.support i x hx).mpr hy
  rw [metricLog,g.radius_sq cover e hx,Real.log_mul (g.pos i x hx).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),Reference.frameWeight,sub_neg_eq_add,add_comm]

omit [SigmaCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] in
theorem metricLog_support (hk : IsCompact K) (h : ∀ x ∉ K, g.radius cover e x ^ 2 = 1) :
    tsupport (metricLog cover e g) ⊆ K ∧ HasCompactSupport (metricLog cover e g) := by
  have hs : tsupport (metricLog cover e g) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_contra ho
    exact hx (by rw [metricLog,h x ho,Real.log_one])
  exact ⟨hs,hk.of_isClosed_subset (isClosed_tsupport _) hs⟩

omit [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X] in
theorem metricLog_local (hy : ∀ᵐ x ∂ν, x ∉ Y)
    (hl : ∀ i, ∀ S : Set X, IsCompact S → S ⊆ U i →
      IntegrableOn (fun x => Real.log (‖e.w i x‖ ^ 2)) S ν) :
    LocallyIntegrable (metricLog cover e g) ν := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  intro x
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨S,hS,hx,hs⟩ := exists_compact_subset (L.isOpen i) hi
  have hwt : ContinuousOn (g.frameWeight i) S :=
    (((g.smooth i).continuousOn.mono hs).log (fun z hz => (g.pos i z (hs hz)).ne')).neg
  refine ⟨S,mem_interior_iff_mem_nhds.mp hx,?_⟩
  apply ((hl i S hS hs).sub (hwt.integrableOn_compact hS)).congr_fun_ae
  filter_upwards [ae_restrict_mem hS.measurableSet,ae_restrict_of_ae hy] with y h₁ h₂
  exact (metricLog_frame cover e g (hs h₁) h₂).symm

variable [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [IsFiniteMeasure ν] in
theorem metricLog_integrable (ht : LocallyIntegrable (metricLog cover e g) ν)
    (hc : HasCompactSupport (metricLog cover e g)) (v : m.B) :
    Integrable (fun x => metricLog cover e g x * m.coeff v x) ν := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have h := LocallyIntegrable.mul_continuous (m.continuous v) ht
  exact (integrableOn_iff_integrable_of_support_subset
    ((subset_tsupport _).trans tsupport_mul_subset_left)).mp (h.integrableOn_isCompact hc)

/-- Compact support of the logarithm allows pairing with every smooth
test form in the total algebra, even without a support condition on v. -/
def logCurrent (ht : LocallyIntegrable (metricLog cover e g) ν)
    (hc : HasCompactSupport (metricLog cover e g)) : m.B →+ ℝ where
  toFun v := ∫ x, metricLog cover e g x * m.coeff v x ∂ν
  map_zero' := by simp [Kahler.Model.coeff]
  map_add' v w := by
    rw [← integral_add (metricLog_integrable cover e g m ht hc v)
      (metricLog_integrable cover e g m ht hc w)]
    simp [Kahler.Model.coeff,mul_add]

/-- The local analytic inputs for the cited Poincaré–Lelong formula.
They involve only the holomorphic equation and the divisor current.
There is no choice of metric in these assumptions. -/
structure LocalPL (TD : m.B →+ ℝ) (e : Equations Y L) : Prop where
  negligible : ∀ᵐ x ∂ν, x ∉ Y
  logarithm : ∀ i, ∀ S : Set X, IsCompact S → S ⊆ U i →
    IntegrableOn (fun x => Real.log (‖e.w i x‖ ^ 2)) S ν
  formula : ∀ i, ∀ v : m.B, IsCompact (m.rep.support v) → m.rep.support v ⊆ U i →
    TD v = ∫ x, Real.log (‖e.w i x‖ ^ 2) * m.coeff (m.D.ddc v) x ∂ν

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem extend_frame_weight {i : I} (hk : IsCompact K) (hi : K ⊆ U i) :
    ∃ f, Regular (H n) (id : X → X) f ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g.frameWeight i := by
  obtain ⟨χ,hs,_,hsupp,h₁,_⟩ := Primitive.cutoff_inside (E := H n) hk (L.isOpen i) hi
  refine ⟨fun x => χ x * g.frameWeight i x,?_,?_⟩
  · intro x
    by_cases hx : x ∈ U i
    · exact (Coordinates.smooth_pull (hs x)).mul (g.frameWeight_smooth hx)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Coordinates.pull_eventually (H n) x
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsupp x) hx))] with z hz
      exact (congrArg (fun a : ℝ => a * g.frameWeight i ((chartAt (H n) x).symm z)) hz).trans
        (zero_mul _)
  · intro x hx
    filter_upwards [h₁ x hx] with y hy
    rw [hy,one_mul]

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [OpensMeasurableSpace X] [IsFiniteMeasure ν] in
private theorem outside_support {a : m.B} {x : X} (hx : x ∉ m.rep.support a) :
    m.ev x a = 0 := by
  rw [m.supp] at hx
  exact of_not_not fun h => hx (subset_closure h)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [IsFiniteMeasure ν] in
theorem metricLog_test (ht : LocallyIntegrable (metricLog cover e g) ν)
    (v : m.B) (hk : IsCompact (m.rep.support v)) :
    Integrable (fun x => metricLog cover e g x * m.coeff (m.D.ddc v) x) ν := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have h := LocallyIntegrable.mul_continuous (m.continuous (m.D.ddc v)) ht
  have hi : m.rep.support (m.D.ddc v) ⊆ m.rep.support v :=
    (m.rep.dsupp _).trans (m.rep.dcsupp _)
  apply (h.integrableOn_isCompact hk).integrable_of_forall_notMem_eq_zero
  intro x hx
  have h₀ : m.ev x (m.D.ddc v) = 0 := outside_support m (mt (@hi x) hx)
  simp [h₀]

/-- On a trivializing open the logarithm differs from log |w|² by
minus the smooth weight. Use a cutoff only for that smooth summand. -/
theorem equation_2_8_frame_integral (hy : ∀ᵐ x ∂ν, x ∉ Y)
    (A : m.B) (ha : ∀ x, m.ev x A = put (g.curvature cover x))
    (ht : LocallyIntegrable (metricLog cover e g) ν)
    {i : I} (v : m.B) (hk : IsCompact (m.rep.support v)) (hi : m.rep.support v ⊆ U i) :
    (∫ x, Real.log (‖e.w i x‖ ^ 2) * m.coeff (m.D.ddc v) x ∂ν) - m.rep.functional (A * v) =
      ∫ x, metricLog cover e g x * m.coeff (m.D.ddc v) x ∂ν := by
  obtain ⟨f,hf,he⟩ := extend_frame_weight g hk hi
  have heq : A * v = m.D.ddc (m.lift f) * v := by
    apply m.faithful
    intro x
    rw [map_mul,map_mul]
    by_cases hx : x ∈ m.rep.support v
    · have hf' : levi (H n) f x = levi (H n) (g.frameWeight i) x :=
        Connection.ddc_congr (Coordinates.pull_eventually (H n) x (he x hx))
      rw [ha,m.ddc hf,g.curvature_frame cover (hi hx)]
      simp only [id_eq,hf']
    · rw [outside_support m hx,mul_zero,mul_zero]
  let z := m.D.ddc v
  have hsub : m.rep.support z ⊆ m.rep.support v := (m.rep.dsupp _).trans (m.rep.dcsupp _)
  have hz := hk.of_isClosed_subset (m.rep.closed z) hsub
  have hprod : IsCompact (m.rep.support (m.lift f * z)) :=
    hz.of_isClosed_subset (m.rep.closed _) (m.rep.product _ _)
  have hid : m.rep.functional (A * v) = ∫ x, m.coeff (m.lift f * z) x ∂ν := by
    rw [heq]
    exact (m.rep.integration.ibp (m.even hf) (β := v) hk).trans (m.integral _ hprod)
  have hint : Integrable (m.coeff (m.lift f * z)) ν :=
    (m.continuous _).integrable_of_hasCompactSupport
      (hprod.of_isClosed_subset (isClosed_tsupport _) (m.support_coeff _))
  rw [hid,sub_eq_iff_eq_add]
  change _ = (∫ x, metricLog cover e g x * m.coeff z x ∂ν) + _
  rw [← integral_add (metricLog_test cover e g m ht v hk) hint]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  change _ * m.coeff z x = _ * _ + m.coeff (m.lift f * z) x
  rw [m.lift_mul hf,id_eq]
  by_cases hv : x ∈ m.rep.support v
  · rw [metricLog_frame cover e g (hi hv) hx,(he x hv).self_of_nhds]
    ring
  · have he' : m.coeff z x = 0 := by
      rw [Kahler.Model.coeff,outside_support m (mt (@hsub x) hv),map_zero,Complex.zero_re]
    rw [he',mul_zero,mul_zero,mul_zero,zero_add]

/-- Apply the local Poincaré–Lelong formula to the integral of the
logarithm of the defining equation. -/
theorem equation_2_8_frame (TD : m.B →+ ℝ) (pl : LocalPL m TD e)
    (A : m.B) (ha : ∀ x, m.ev x A = put (g.curvature cover x))
    (ht : LocallyIntegrable (metricLog cover e g) ν)
    {i : I} (v : m.B) (hk : IsCompact (m.rep.support v)) (hi : m.rep.support v ⊆ U i) :
    TD v - m.rep.functional (A * v) =
      ∫ x, metricLog cover e g x * m.coeff (m.D.ddc v) x ∂ν := by
  rw [pl.formula i v hk hi]
  exact equation_2_8_frame_integral cover e g m pl.negligible A ha ht v hk hi

private theorem weighted_sum {R : Type} [Ring R] [Algebra ℂ R] {S : Type} [Fintype S]
    (v : R) (f : S → ℝ) (h : ∑ i, f i = 1) :
    ∑ i, algebraMap ℂ R (f i) * v = v := by
  rw [← Finset.sum_mul,← map_sum,← Complex.ofReal_sum,h,Complex.ofReal_one,map_one,one_mul]

omit [OpensMeasurableSpace X] [IsFiniteMeasure ν] in
include cover in
/-- A compactly supported form is a finite sum of compactly supported
forms in the trivializing opens. -/
theorem localize_test (ho : ∀ i, IsOpen (U i)) (v : m.B) (hk : IsCompact (m.rep.support v)) :
    ∃ (s : Finset I) (a : ↥s → m.B), (∑ i, a i) = v ∧
      ∀ i, IsCompact (m.rep.support (a i)) ∧ m.rep.support (a i) ⊆ U i.val := by
  classical
  let := Gluing.real_manifold (H n) X
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr (cover x))
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H n) hk.isClosed
    (fun i : ↥s => U i.val) (fun i => ho i.val) (by
      intro x hx
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hi'⟩)
  have hr (i : ↥s) : Regular (H n) (id : X → X) (φ i) :=
    fun x => Coordinates.smooth_pull ((φ i).contMDiff x)
  refine ⟨s,fun i => m.lift (φ i) * v,?_,?_⟩
  · apply m.faithful
    intro x
    rw [map_sum]
    simp_rw [map_mul,m.value (hr _),put_scalar,id_eq]
    by_cases hx : x ∈ m.rep.support v
    · exact weighted_sum (m.ev x v) (fun i => φ i x)
        (φ.sum_finsupport' x hx (Finset.subset_univ _))
    · simp [outside_support m hx]
  · intro i
    refine ⟨hk.of_isClosed_subset (m.rep.closed _) (m.rep.product _ _),?_⟩
    rw [m.supp]
    apply Set.Subset.trans _ (hφ i)
    apply closure_mono
    intro x hx
    change (φ i) x ≠ 0
    intro h
    apply hx
    rw [map_mul,m.value (hr i),id_eq,h,put_scalar,Complex.ofReal_zero,map_zero,zero_mul]

/-- Compactness is required of the test, even when the metric
logarithm need not have compact support. -/
theorem metric_current (TD : m.B →+ ℝ) (pl : LocalPL m TD e)
    (A : m.B) (ha : ∀ x, m.ev x A = put (g.curvature cover x))
    (v : m.B) (hv : IsCompact (m.rep.support v)) :
    TD v - m.rep.functional (A * v) =
      ∫ x, metricLog cover e g x * m.coeff (m.D.ddc v) x ∂ν := by
  have ht := metricLog_local cover e g pl.negligible pl.logarithm
  obtain ⟨s,a,he,h⟩ := localize_test cover m L.isOpen v hv
  calc
    _ = ∑ i, (TD (a i) - m.rep.functional (A * a i)) := by
      rw [Finset.sum_sub_distrib,← map_sum,← map_sum,← Finset.mul_sum,he]
    _ = ∑ i, ∫ x, metricLog cover e g x * m.coeff (m.D.ddc (a i)) x ∂ν :=
      Finset.sum_congr rfl (fun i _ =>
        equation_2_8_frame cover e g m TD pl A ha ht (a i) (h i).1 (h i).2)
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => metricLog_test cover e g m ht (a i) (h i).1)]
      apply integral_congr_ae
      filter_upwards with x
      rw [← he]
      simp only [Forms.Calculus.ddc,Kahler.Model.coeff,map_sum,Complex.re_sum,Finset.mul_sum]

/-- The current identity for every smooth flat metric in Theorem 1.1. -/
theorem flat_log_current (TD : m.B →+ ℝ) (pl : LocalPL m TD e)
    (hg : ∀ x, g.curvature cover x = 0) (v : m.B) (hv : IsCompact (m.rep.support v)) :
    (∫ x, metricLog cover e g x * m.coeff (m.D.ddc v) x ∂ν) = TD v := by
  have h := metric_current cover e g m TD pl 0 (fun x => by rw [hg,map_zero,map_zero]) v hv
  simpa only [zero_mul,map_zero,sub_zero] using h.symm

/-- Version 7, (2.8) on all compact tests, for the actual current of
the logarithm of the squared norm of the canonical section. -/
theorem equation_2_8 (TD : m.B →+ ℝ) (pl : LocalPL m TD e)
    (A : m.B) (ha : ∀ x, m.ev x A = put (g.curvature cover x))
    (hk : IsCompact K) (hout : ∀ x ∉ K, g.radius cover e x ^ 2 = 1) :
    ∃ t : m.B →+ ℝ, (∀ z, t z = ∫ x, metricLog cover e g x * m.coeff z x ∂ν) ∧
      ∀ v, IsCompact (m.rep.support v) →
        TD v - m.rep.functional (A * v) = t (m.D.ddc v) := by
  have ht := metricLog_local cover e g pl.negligible pl.logarithm
  have hc := (metricLog_support cover e g hk hout).2
  refine ⟨logCurrent cover e g m ht hc,fun _ => rfl,?_⟩
  exact metric_current cover e g m TD pl A ha

end DivisorNeighborhoods.Trace
