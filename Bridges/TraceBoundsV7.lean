module

public import Bridges.TraceErrorV7

/-!
# Bounded coefficients in the error integral of Lemma 2.2

The tangent frame is only measurable. At a point choose test functions
whose gradients agree there with an orthonormal basis. The Gram matrix
of those gradients and the error pairing on them are continuous by the
smooth volume coefficient formula. The Gram matrix stays invertible
nearby. This gives bounds and measurability in the original frame
without differentiating the frame.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.MetricFrame
open Set Filter Kahler Exterior MeasureTheory ANNS.ChapterIII ComplexTangent
open scoped Topology InnerProductSpace Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

section Gram
open InnerProductSpace
variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ Z) (g : ι → X → Z)

private def synthesis (x : X) : Z →L[ℝ] Z := ∑ i, rankOne ℝ (g i x) (b i)
private def analysis (x : X) : Z →L[ℝ] Z := ∑ i, rankOne ℝ (b i) (g i x)

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem gram_center (x : X) (hx : ∀ i, g i x = b i) :
    analysis b g x * synthesis b g x = 1 := by
  have h : (∑ i, rankOne ℝ (b i) (b i)) = 1 := by
    apply ContinuousLinearMap.ext
    intro z
    simpa only [sum_apply,one_apply_eq_self,rankOne_apply,
      OrthonormalBasis.repr_apply_apply] using b.sum_repr z
  simp only [analysis,synthesis,hx,h,one_mul]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem entries_continuous (D : X → Z →L[ℝ] Z)
    (hd : ∀ i j, Continuous (fun x => ⟪D x (g j x),g i x⟫_ℝ)) :
    Continuous (fun x => analysis b g x * D x * synthesis b g x) := by
  have he (x : X) : analysis b g x * D x * synthesis b g x =
      ∑ i, ∑ j, ⟪D x (g j x),g i x⟫_ℝ • rankOne ℝ (b i) (b j) := by
    simp only [analysis,synthesis,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    apply ContinuousLinearMap.ext
    intro z
    simp only [mul_apply_eq_comp,smul_apply,rankOne_apply,
      map_smul,smul_smul,real_inner_comm (g i x),mul_comm]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hd i j).smul continuous_const

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
private theorem pair_measurable (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (analysis b g) μ ∧ AEStronglyMeasurable (synthesis b g) μ := by
  constructor
  · apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hc : Continuous (fun z : Z => rankOne ℝ (b i) z) := (rankOne ℝ (b i)).continuous
    exact hc.comp_aestronglyMeasurable (hg i)
  · apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hc : Continuous (fun z : Z => rankOne ℝ z (b i)) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hg i)

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem pair_bounded (hg : ∀ i, ∃ L, ∀ x, ‖g i x‖ ≤ L) :
    ∃ L, ∀ x, ‖analysis b g x‖ ≤ L ∧ ‖synthesis b g x‖ ≤ L := by
  choose L hL using hg
  refine ⟨∑ i, ‖b i‖ * L i,fun x => ⟨?_,?_⟩⟩
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_rankOne]
    exact mul_le_mul_of_nonneg_left (hL i x) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_rankOne,mul_comm]
    exact mul_le_mul_of_nonneg_left (hL i x) (norm_nonneg _)

variable [FiniteDimensional ℝ Z]

/-- Invert the Gram matrix to write the operator in the measurable frame. -/
private theorem recover (A S D : Z →L[ℝ] Z) (h : IsUnit (A * S)) :
    S * (Ring.inverse (A * S) * (A * D * S) * Ring.inverse (A * S)) * A = D := by
  have hleft : (Ring.inverse (A * S) * A) * S = 1 := by
    rw [mul_assoc,Ring.inverse_mul_cancel _ h]
  have hright : S * (Ring.inverse (A * S) * A) = 1 := by
    have h₁ : Function.LeftInverse (Ring.inverse (A * S) * A) S :=
      fun z => congrArg (fun f : Z →L[ℝ] Z => f z) hleft
    have hs : Function.Surjective S :=
      LinearMap.surjective_of_injective (f := S.toLinearMap) h₁.injective
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := hs z
    exact congrArg S (h₁ w)
  calc
    _ = (S * (Ring.inverse (A * S) * A)) * D *
        (S * (Ring.inverse (A * S) * A)) := by simp only [mul_assoc]
    _ = D := by rw [hright,one_mul,mul_one]

end Gram

section Compact

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
private theorem finite_measurable {S : X → Set X} {D : X → Z →L[ℝ] Z}
    (hs : ∀ x, MeasurableSet (S x)) (hm : ∀ x, AEStronglyMeasurable D (μ.restrict (S x)))
    (t : Finset X) : AEStronglyMeasurable ((⋃ x ∈ t, S x).indicator D) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (aestronglyMeasurable_const (μ := μ) (b := (0 : Z →L[ℝ] Z)))
  | @insert x t hx ih =>
    have he : (⋃ y ∈ insert x t, S y).indicator D =
        (S x).piecewise D ((⋃ y ∈ t, S y).indicator D) := by
      funext y
      by_cases hy : y ∈ S x <;> simp [Set.piecewise,Set.indicator,hy]
    rw [he]
    exact AEStronglyMeasurable.piecewise (hs x).nullMeasurableSet (hm x) ih.restrict

private theorem compact_bounds [T2Space X] (D : X → Z →L[ℝ] Z)
    (hloc : ∀ x, ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧
      AEStronglyMeasurable D (μ.restrict K) ∧ ∃ L, ∀ y ∈ K, ‖D y‖ ≤ L)
    {O : Set X} (ho : MeasurableSet O) (hk : IsCompact (closure O)) :
    AEStronglyMeasurable (O.indicator D) μ ∧ ∃ L, ∀ x, ‖O.indicator D x‖ ≤ L := by
  classical
  choose S hs hi hm L hL using hloc
  obtain ⟨t,_,ht⟩ := hk.elim_nhds_subcover S fun x _ => mem_interior_iff_mem_nhds.mp (hi x)
  constructor
  · rw [aestronglyMeasurable_indicator_iff ho]
    apply AEStronglyMeasurable.mono_set (subset_closure.trans ht)
    exact (aestronglyMeasurable_indicator_iff
      (MeasurableSet.biUnion t.countable_toSet (fun x _ => (hs x).measurableSet))).mp
      (finite_measurable (fun x => (hs x).measurableSet) hm t)
  · obtain ⟨M,hM⟩ := (t.finite_toSet.image L).bddAbove
    refine ⟨max M 0,fun y => ?_⟩
    by_cases hy : y ∈ O
    · rw [Set.indicator_of_mem hy]
      obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (ht (subset_closure hy))
      exact (hL x y h).trans ((hM ⟨x,hx,rfl⟩).trans (le_max_left _ _))
    · rw [Set.indicator_of_notMem hy,norm_zero]
      exact le_max_right _ _

end Compact

section Local
variable [CompleteSpace Z] [FiniteDimensional ℝ Z] [LocallyCompactSpace X]
    [T2Space X]
    {ι : Type} [Fintype ι]

/-- On a compact neighborhood the two matrices in the test basis vary
continuously, even if the individual gradient components do not. -/
private theorem local_bounds (b : OrthonormalBasis ι ℝ Z) (g : ι → X → Z)
    (D : X → Z →L[ℝ] Z) (x : X) (hx : ∀ i, g i x = b i)
    (hm : ∀ i, AEStronglyMeasurable (g i) μ)
    (hb : ∀ i, ∃ L, ∀ y, ‖g i y‖ ≤ L)
    (hg : ∀ i j, Continuous (fun y => ⟪g j y,g i y⟫_ℝ))
    (hd : ∀ i j, Continuous (fun y => ⟪D y (g j y),g i y⟫_ℝ)) :
    ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ AEStronglyMeasurable D (μ.restrict K) ∧
      ∃ L, ∀ y ∈ K, ‖D y‖ ≤ L := by
  let A := analysis b g
  let S := synthesis b g
  let G := fun y => A y * S y
  let E := fun y => A y * D y * S y
  have hG : Continuous G := by
    simpa only [mul_one] using (entries_continuous b g (fun _ => 1) hg)
  have hE : Continuous E := entries_continuous b g D hd
  have hx' : IsUnit (G x) := by
    rw [show G x = 1 from gram_center b g x hx]
    exact isUnit_one
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset (Units.isOpen.preimage hG) hx'
  have hu (y : X) (hy : y ∈ K) : IsUnit (G y) := hsub hy
  let Q := fun y => Ring.inverse (G y) * E y * Ring.inverse (G y)
  have hq : ContinuousOn Q K := by
    have hi : ContinuousOn (fun y => Ring.inverse (G y)) K := by
      intro y hy
      have h : ContinuousAt Ring.inverse (G y) := NormedRing.inverse_continuousAt (hu y hy).unit
      exact (h.comp hG.continuousAt).continuousWithinAt
    exact (hi.mul hE.continuousOn).mul hi
  have he (y : X) (hy : y ∈ K) : S y * Q y * A y = D y :=
    recover (A y) (S y) (D y) (hu y hy)
  refine ⟨K,hK,hxK,?_,?_⟩
  · obtain ⟨ha,hs⟩ := pair_measurable b g hm
    have hme : AEStronglyMeasurable (S * Q * A) (μ.restrict K) :=
      (hs.restrict.mul (hq.aestronglyMeasurable hK.measurableSet)).mul ha.restrict
    exact hme.congr (by filter_upwards [ae_restrict_mem hK.measurableSet] with y hy using he y hy)
  · obtain ⟨L,hL⟩ := pair_bounded b g hb
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hq
    refine ⟨L * M * L, fun y hy => ?_⟩
    have h₁ : ‖S y‖ ≤ L := (hL y).2
    have h₂ : ‖A y‖ ≤ L := (hL y).1
    rw [← he y hy]
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul h₁ (hM y hy) (norm_nonneg _) ((norm_nonneg _).trans h₁)))
      h₂ (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h₁) ((norm_nonneg _).trans (hM y hy))))

end Local

variable {n : ℕ} [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℂ,H n) ∞ X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Real coordinate functions times a compactly supported cutoff. -/
theorem test_differential (x : X) (l : H n →L[ℝ] ℝ) :
    ∃ f : smoothTests (H n) X, diff (H n) f.val x = l := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let e := chartAt (H n) x
  have hx := mem_chart_source (H n) x
  obtain ⟨K,hK,hxK,hKe⟩ := exists_compact_subset e.open_source hx
  obtain ⟨u,hu,hu',_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) 𝓘(ℝ,H n) (isClosed_singleton (x := x)) (singleton_subset_iff.mpr hxK)
  rw [nhdsSet_singleton] at hu
  let f := fun y => u y * l (e y)
  have hz (y : X) (hy : y ∉ K) : f y = 0 := by simp [f,hu' y hy]
  have hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f := by
    intro y
    by_cases hy : y ∈ K
    · have hc : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ e y :=
        contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (hKe hy))
      exact (u.contMDiff y).mul ((l.contMDiff _).comp y hc)
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z h
      exact hz z h
  have hk : HasCompactSupport f := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun y h => by_contra fun hy => h (hz y hy)) hK.isClosed
  refine ⟨⟨⟨f,hf⟩,hk⟩,?_⟩
  have he : localFn (H n) f x =ᶠ[𝓝 (e x)] ⇑l := by
    filter_upwards [Coordinates.pull_eventually (H n) x hu,
      e.open_target.mem_nhds (e.map_source hx)] with z h hz
    change u (e.symm z) * l (e (e.symm z)) = l z
    rw [h,e.right_inv hz,one_mul]
  exact he.fderiv_eq.trans l.hasFDerivAt.fderiv

variable [CompleteSpace Z] [FiniteDimensional ℝ Z]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    (F : MetricFrame m Z) {Ω : TopologicalSpace.Opens X} (s : SteinCover n Ω)
    (hF : ∀ x, Function.Bijective (F.frame x))

include hF in
omit [FiniteDimensional ℝ Z] [OpensMeasurableSpace X] in
/-- A single test gradient can realize every vector at a given point. -/
theorem test_gradient (x : X) (z : Z) :
    ∃ f : smoothTests (H n) X, gradientField F.frame f x = z := by
  obtain ⟨f,hf⟩ := test_differential x (F.covector hF x z)
  refine ⟨f,?_⟩
  rw [gradientField,hf]
  have he : (F.covector hF x z).comp (F.frame x) = InnerProductSpace.toDual ℝ Z z := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (InnerProductSpace.toDual ℝ Z z) ((F.coordinates hF x).symm_apply_apply v)
  rw [he,LinearIsometryEquiv.symm_apply_apply]

omit [OpensMeasurableSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X] in
/-- Before restriction to Ω the entries on smooth gradients are continuous. -/
theorem error_entry (j : s.ι) (v w : smoothTests (H n) X) :
    Continuous (fun x => ⟪F.errorCoeff hF x (levi (H n) (s.weights.φ j) x)
      (gradientField F.frame v x),gradientField F.frame w x⟫_ℝ) := by
  let B := m.D.d (m.lift v.val) * (m.D.dc (m.lift w.val) *
    (m.D.ddc (m.lift (s.weights.φ j)) * m.Ω ^ (n-2)))
  have h (f : smoothTests (H n) X) : Regular (H n) (id : X → X) f.val :=
    fun x => Coordinates.smooth_pull (f.val.contMDiff x)
  have hφ : Regular (H n) (id : X → X) (s.weights.φ j) :=
    fun x => Coordinates.smooth_pull (s.weights.smooth j x)
  apply ((m.continuous B).div_const ((n-2).factorial : ℝ)).congr
  intro x
  simp only [B,map_mul,map_pow,m.d (h v),m.dc (h w),m.ddc hφ,id_eq,F.errorCoeff_gradient]

/-- The coefficients in the last integral of Lemma 2.2 are measurable
and bounded. Only after the local estimate do we extend by zero. -/
theorem error_bounds (hk : IsCompact (closure (Ω : Set X))) (j : s.ι) :
    AEStronglyMeasurable (F.errorOp s hF j) μ ∧ ∃ L, ∀ x, ‖F.errorOp s hF j x‖ ≤ L := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let D := fun x => F.errorCoeff hF x (levi (H n) (s.weights.φ j) x)
  have he : F.errorOp s hF j = (Ω : Set X).indicator D := by
    funext x
    by_cases hx : x ∈ Ω <;>
      simp [errorOp,weightOperator,Set.indicator,hx,D,LocalWeights.errorForm]
  rw [he]
  refine compact_bounds D ?_ Ω.isOpen.measurableSet hk
  intro x
  let b := stdOrthonormalBasis ℝ Z
  choose f hf using fun i => F.test_gradient hF x (b i)
  let g := fun i => gradientField F.frame (f i)
  refine local_bounds b g D x hf (fun i => F.meas (f i)) (fun i => F.bound (f i)) ?_
    (fun i l => F.error_entry s hF j (f l) (f i))
  intro i l
  simp only [g,F.pairing]
  exact continuous_const.mul (m.continuous _)

end DivisorNeighborhoods.Trace.MetricFrame
