module

public import Bridges.TraceCotangentV7
public import Bridges.RealAxes

/-!
# Measurable real frames for the energy space of Section 2

The unitary basis chosen at each point need not vary measurably.
Use tests with prescribed differentials and orthogonalize their gradients
near each point. Only the pairings of test gradients enter the resulting
coordinate functions. A countable cover then gives measurable coordinates.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.MetricFrame
open Set Filter Kahler Exterior MeasureTheory ANNS.ChapterIII ComplexTangent
open scoped Topology InnerProductSpace Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

section Orthogonalize

variable {X V Z ι : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ Z) (g : V → X → Z)
    (hg : ∀ v w, Continuous fun y => ⟪g v y,g w y⟫_ℝ)
    (hs : ∀ x z, ∃ v, g v x = z)

include hg in
private theorem local_axes_aux (x : X) {t : ι → V} (ht : ∀ i, g (t i) x = b i)
    (s : Finset ι) :
    ∃ u : ι → X → Z, (∀ i ∈ s, u i x = b i) ∧
      (∀ i ∈ s, ∀ v, Measurable (fun y => ⟪u i y,g v y⟫_ℝ) ∧
        ContinuousAt (fun y => ⟪u i y,g v y⟫_ℝ) x) ∧
      ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ∀ j ∈ s, ⟪u i y,u j y⟫_ℝ = if i = j then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hx,hc,ho⟩ := ih
    let r := fun y => g (t i) y - ∑ j ∈ s, ⟪u j y,g (t i) y⟫_ℝ • u j y
    have hr : r x = b i := by
      have hz (j) (hj : j ∈ s) : ⟪u j x,g (t i) x⟫_ℝ = 0 := by
        rw [hx j hj,ht,orthonormal_iff_ite.mp b.orthonormal,ite_eq_right (show j ≠ i by
          rintro rfl; exact hi hj)]
      unfold r
      rw [Finset.sum_eq_zero (fun j hj => by rw [hz j hj,zero_smul]),sub_zero,ht]
    have hr' (v : V) : Measurable (fun y => ⟪r y,g v y⟫_ℝ) ∧
        ContinuousAt (fun y => ⟪r y,g v y⟫_ℝ) x := by
      simp only [r,inner_sub_left,sum_inner,real_inner_smul_left]
      refine ⟨(hg _ _).measurable.sub (Finset.measurable_fun_sum _ ?_),
        (hg _ _).continuousAt.sub (by
          exact tendsto_finsetSum _ (fun j hj => ((hc j hj (t i)).2.mul (hc j hj v).2).tendsto))⟩
      · exact fun j hj => (hc j hj _).1.mul (hc j hj _).1
    let a := fun y => Real.sqrt ⟪r y,g (t i) y⟫_ℝ
    have ha : a x = 1 := by
      simp only [a,hr,ht,orthonormal_iff_ite.mp b.orthonormal,ite_true,Real.sqrt_one]
    let w := fun y => (a y)⁻¹ • r y
    have hw : w x = b i := by simp [w,ha,hr]
    have hh : ContinuousAt a x := (hr' (t i)).2.sqrt
    have hw' (v : V) : Measurable (fun y => ⟪w y,g v y⟫_ℝ) ∧
        ContinuousAt (fun y => ⟪w y,g v y⟫_ℝ) x := by
      simp only [w,real_inner_smul_left]
      exact ⟨(hr' (t i)).1.sqrt.inv.mul (hr' v).1,
        (hh.inv₀ (by rw [ha]; exact one_ne_zero)).mul (hr' v).2⟩
    refine ⟨fun j => if j = i then w else u j,?_,?_,?_⟩
    · intro j hj
      dsimp only
      split
      · subst j; exact hw
      · exact hx j ((Finset.mem_insert.mp hj).resolve_left ‹_›)
    · intro j hj
      dsimp only
      split
      · exact hw'
      · exact hc j ((Finset.mem_insert.mp hj).resolve_left ‹_›)
    filter_upwards [ho,hh.eventually_ne (show a x ≠ 0 by rw [ha]; exact one_ne_zero)] with y hy hy'
    have hperp (j) (hj : j ∈ s) : ⟪r y,u j y⟫_ℝ = 0 := by
      simp only [r,inner_sub_left,sum_inner,real_inner_smul_left]
      rw [Finset.sum_eq_single_of_mem j hj (fun k hk h => by rw [hy k hk j hj,ite_eq_right h,mul_zero]),
        hy j hj j hj,ite_eq_left rfl,mul_one,real_inner_comm,sub_self]
    have hwperp (j) (hj : j ∈ s) : ⟪w y,u j y⟫_ℝ = 0 := by
      rw [show w y = (a y)⁻¹ • r y from rfl,real_inner_smul_left,hperp j hj,mul_zero]
    have hnorm : ⟪w y,w y⟫_ℝ = 1 := by
      have he : ⟪r y,r y⟫_ℝ = ⟪r y,g (t i) y⟫_ℝ := by
        conv_lhs => rhs; unfold r
        rw [inner_sub_right,inner_sum,Finset.sum_eq_zero (fun j hj => by
          rw [real_inner_smul_right,hperp j hj,mul_zero]),sub_zero]
      have hsq : a y ^ 2 = ⟪r y,r y⟫_ℝ := by
        rw [show a y = Real.sqrt ⟪r y,g (t i) y⟫_ℝ from rfl,← he,real_inner_self_eq_norm_sq,
          Real.sq_sqrt (sq_nonneg _)]
      rw [show w y = (a y)⁻¹ • r y from rfl,real_inner_smul_left,real_inner_smul_right,
        ← hsq,sq,inv_mul_cancel_left₀ hy',inv_mul_cancel₀ hy']
    intro j hj k hk
    by_cases hj' : j = i
    · subst j
      by_cases hk' : k = i
      · subst k; simpa only [ite_true] using hnorm
      · simp [hk',Ne.symm hk',hwperp k ((Finset.mem_insert.mp hk).resolve_left hk')]
    · by_cases hk' : k = i
      · subst k
        simp only [ite_eq_right hj',ite_true]
        rw [real_inner_comm,hwperp j ((Finset.mem_insert.mp hj).resolve_left hj')]
      · simpa only [ite_eq_right hj',ite_eq_right hk'] using hy j ((Finset.mem_insert.mp hj).resolve_left hj')
          k ((Finset.mem_insert.mp hk).resolve_left hk')

include b hg hs in
/-- Choose a pointwise orthonormal basis in which all test gradients
have measurable coordinates, using a countable disjoint refinement. -/
theorem measurable_axes [Nonempty ι] [SecondCountableTopology X] [FiniteDimensional ℝ Z] :
    ∃ B : X → OrthonormalBasis ι ℝ Z,
      ∀ i v, Measurable (fun x => ⟪B x i,g v x⟫_ℝ) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨fun _ => b,fun _ _ => by
      intro T hT
      convert (MeasurableSet.empty (α := X)) using 1
      ext y
      exact isEmptyElim y⟩
  | inr h =>
    have loc (x : X) : ∃ (u : ι → X → Z) (W : Set X), x ∈ W ∧ IsOpen W ∧
        (∀ y ∈ W, Orthonormal ℝ (fun i => u i y)) ∧
        ∀ i v, Measurable (fun y => ⟪u i y,g v y⟫_ℝ) := by
      choose t ht using fun i => hs x (b i)
      obtain ⟨u,_,hc,ho⟩ := local_axes_aux b g hg x ht Finset.univ
      obtain ⟨W,hW,hw,hx⟩ := mem_nhds_iff.mp ho
      refine ⟨u,W,hx,hw,fun y hy => orthonormal_iff_ite.mpr fun i j =>
        hW hy i (Finset.mem_univ _) j (Finset.mem_univ _),?_⟩
      exact fun i v => (hc i (Finset.mem_univ _) v).1
    choose u W hx hw ho hm using loc
    obtain ⟨S,hS,hcov⟩ := TopologicalSpace.countable_cover_nhds fun x => (hw x).mem_nhds (hx x)
    obtain ⟨x⟩ := h
    obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃ y ∈ S, W y)
    obtain ⟨e,rfl⟩ := hS.exists_eq_range ⟨z,hz⟩
    let U := fun j => W (e j)
    have he : ∀ y, ∃ j, y ∈ disjointed U j := by
      intro y
      apply mem_iUnion.mp
      rw [iUnion_disjointed]
      obtain ⟨a,⟨j,rfl⟩,hj⟩ := mem_iUnion₂.mp
        (hcov.symm ▸ mem_univ y : y ∈ ⋃ a ∈ range e, W a)
      exact mem_iUnion.mpr ⟨j,hj⟩
    choose J hJ using he
    let a := fun y i => u (e (J y)) i y
    have ha (y) : Orthonormal ℝ (a y) := ho _ y (disjointed_subset U _ (hJ y))
    have hspan (y) : ⊤ ≤ Submodule.span ℝ (range (a y)) :=
      ((ha y).linearIndependent.span_eq_top_of_card_eq_finrank
        (Module.finrank_eq_card_basis b.toBasis).symm).ge
    refine ⟨fun y => OrthonormalBasis.mk (ha y) (hspan y),?_⟩
    intro i v
    simp only [OrthonormalBasis.coe_mk]
    intro T hT
    have eq : (fun y => ⟪a y i,g v y⟫_ℝ) ⁻¹' T =
        ⋃ j, disjointed U j ∩ (fun y => ⟪u (e j) i y,g v y⟫_ℝ) ⁻¹' T := by
      ext y
      refine ⟨fun hy => mem_iUnion.mpr ⟨J y,hJ y,hy⟩,fun hy => ?_⟩
      obtain ⟨j,hj,hmem⟩ := mem_iUnion.mp hy
      have hj' : J y = j := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_disjointed U hne) (hJ y) hj
      simpa only [a,hj',mem_preimage] using hmem
    rw [eq]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.disjointed
      (f := U) (fun j => (hw (e j)).measurableSet) j).inter (hm (e j) i v hT)

end Orthogonalize

abbrev Tangent (n : ℕ) := EuclideanSpace ℝ (Fin n × Bool)

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [T2Space X] [SigmaCompactSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X}
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))

private def axes (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) : Tangent n ≃L[ℝ] H n :=
  ((EuclideanSpace.basisFun (Fin n × Bool) ℝ).toBasis.equiv
    (Module.Basis.mk (axes_independent b) (axes_span b).ge) (Equiv.refl _)).toContinuousLinearEquiv

private theorem axes_apply (b : H n ≃ₗ[ℂ] (Fin n → ℂ)) (i : Fin n × Bool) :
    axes b (EuclideanSpace.basisFun (Fin n × Bool) ℝ i) = realAxes b i := by
  let B := (EuclideanSpace.basisFun (Fin n × Bool) ℝ).toBasis
  let A := Module.Basis.mk (axes_independent b) (axes_span b).ge
  change (B.equiv A (Equiv.refl _)) (B i) = _
  rw [Module.Basis.equiv_apply]
  simp only [A,Module.Basis.coe_mk,Equiv.refl_apply]

private def referenceAxes (k : Background (H n) X) (x : X) :=
  axes (k.frame (LinearEquiv.refl ℂ (H n)) x)

private def initial (k : Background (H n) X) (x : X) :=
  (referenceAxes k x).toContinuousLinearMap

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] [IsManifold 𝓘(ℂ,H n) ∞ X] in
/-- In the real axes of a pointwise unitary frame, the inner product of
gradients equals the mixed exterior coefficient. -/
private theorem energy (hn : 1 ≤ n) (v w : smoothTests (H n) X) (x : X) :
    ⟪gradientField (initial k) v x,gradientField (initial k) w x⟫_ℝ =
      (4 * Real.pi / (n-1).factorial) *
        m.coeff (m.D.d (m.lift v.val) * (m.D.dc (m.lift w.val) * m.Ω ^ (n-1))) x := by
  let b := k.frame (LinearEquiv.refl ℂ (H n)) x
  have h (u : smoothTests (H n) X) : Regular (H n) (id : X → X) u.val :=
    fun y => Coordinates.smooth_pull (u.val.contMDiff y)
  have he : m.ev x m.Ω = put (omega b) := m.omega_eval x
  have hnrm : m.top x (vol b) = 1 := by
    have hh := m.normal x
    rw [he] at hh
    exact hh
  rw [Model.coeff,map_mul (m.ev x),map_mul (m.ev x),map_pow (m.ev x),he,m.d (h v),m.dc (h w),
    cotangent_top b _ _ hn _ hnrm]
  let B := EuclideanSpace.basisFun (Fin n × Bool) ℝ
  have hi (u : smoothTests (H n) X) (i : Fin n × Bool) :
      ⟪gradientField (initial k) u x,B i⟫_ℝ = diff (H n) u.val x (realAxes b i) := by
    rw [← InnerProductSpace.toDual_apply_apply,gradientField,LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (diff (H n) u.val x) (axes_apply b i)
  rw [← B.sum_inner_mul_inner,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [hi,real_inner_comm (gradientField (initial k) w x) _,realAxes,ite_true,
    Bool.false_eq_true,ite_false,id_eq]
  ring

omit [IsFiniteMeasureOnCompacts μ] in
/-- A real orthonormal frame for which every compactly supported smooth
test has a measurable gradient. The construction uses no regularity
assumption on the choice of a pointwise unitary frame. -/
theorem exists_frame (hn : 1 ≤ n) :
    ∃ F : MetricFrame m (Tangent n), ∀ x, Function.Bijective (F.frame x) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let B := EuclideanSpace.basisFun (Fin n × Bool) ℝ
  let g := gradientField (initial k)
  have hg (v w : smoothTests (H n) X) : Continuous (fun x => ⟪g v x,g w x⟫_ℝ) := by
    simp only [g,energy m hn]
    exact continuous_const.mul (m.continuous _)
  have onto (x : X) (z : Tangent n) : ∃ v : smoothTests (H n) X, g v x = z := by
    let a := (InnerProductSpace.toDual ℝ _ z).comp (referenceAxes k x).symm.toContinuousLinearMap
    obtain ⟨v,hv⟩ := test_differential x a
    refine ⟨v,?_⟩
    have he : a.comp (initial k x) = InnerProductSpace.toDual ℝ _ z := by
      apply ContinuousLinearMap.ext
      intro w
      exact congrArg (InnerProductSpace.toDual ℝ _ z) ((referenceAxes k x).symm_apply_apply w)
    change gradientField (initial k) v x = z
    rw [gradientField,hv,he,LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨A,hA⟩ := measurable_axes B g hg onto
  let R := fun x => (A x).equiv B (Equiv.refl _)
  let F := fun x => (initial k x).comp (R x).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hF (v : smoothTests (H n) X) (x : X) : gradientField F v x = R x (g v x) := by
    apply (InnerProductSpace.toDual ℝ _).injective
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := (R x).surjective z
    rw [InnerProductSpace.toDual_apply_apply (x := R x (g v x)),LinearIsometryEquiv.inner_map_map,
      ← InnerProductSpace.toDual_apply_apply]
    change InnerProductSpace.toDual ℝ _ ((InnerProductSpace.toDual ℝ _).symm _) _ =
      InnerProductSpace.toDual ℝ _ ((InnerProductSpace.toDual ℝ _).symm _) _
    rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
    change diff (H n) v.val x (initial k x ((R x).symm (R x w))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  refine ⟨⟨F,?_,?_⟩,fun x => (referenceAxes k x).bijective.comp (R x).symm.bijective⟩
  · intro v
    rw [show gradientField F v = fun x => R x (g v x) from funext (hF v)]
    simp only [R,OrthonormalBasis.equiv_apply,OrthonormalBasis.repr_apply_apply]
    apply StronglyMeasurable.aestronglyMeasurable
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (hA i v).stronglyMeasurable.smul stronglyMeasurable_const
  · intro v w x
    rw [hF,hF,LinearIsometryEquiv.inner_map_map]
    exact energy m hn v w x

/-- Poincaré on the smooth auxiliary domains of Lemma 2.1, in terms
of the scalar energy density. The statement makes no choice of frame. -/
def EnergyPoincare : Prop :=
  ∀ V : Set X, RegularDomain (H n) V → ∃ C : ℝ, ∀ u ∈ testsIn (H n) V,
    ‖testInclusion μ u‖ ≤ C * Real.sqrt (∫ x,
      (4 * Real.pi / (n-1).factorial) *
        m.coeff (m.D.d (m.lift u.val) * (m.D.dc (m.lift u.val) * m.Ω ^ (n-1))) x ∂μ)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
theorem poincare (F : MetricFrame m (Tangent n)) (hp : EnergyPoincare m) :
    SmoothPoincare μ F.grad := by
  intro V hV
  obtain ⟨a,ha⟩ := hp V hV
  refine ⟨a,fun u hu => ?_⟩
  have he : ‖F.grad u‖ ^ 2 = ∫ x, (4 * Real.pi / (n-1).factorial) *
      m.coeff (m.D.d (m.lift u.val) * (m.D.dc (m.lift u.val) * m.Ω ^ (n-1))) x ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [F.grad_ae u] with x hx
    rw [hx,F.pairing]
  have hb := ha u hu
  rwa [← he,Real.sqrt_sq (norm_nonneg _)] at hb

end DivisorNeighborhoods.Trace.MetricFrame
