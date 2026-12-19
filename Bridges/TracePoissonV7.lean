module

public import Bridges.TraceEqualityV7

/-!
# The variational Dirichlet problem of Lemma 2.1

Zero extension places the test pairs (function, differential) in the
same two L² spaces for every open subset of the ambient manifold. The
closure of those pairs is the Dirichlet space. Transfer the smooth-domain
Poincaré estimate to this closure before applying the Riesz theorem.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler
open scoped Topology InnerProductSpace Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

section Container
variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] {Ω : Set M}

/-- The smooth domains to which the usual Dirichlet Poincaré inequality
is applied. Each is a component of a regular superlevel. -/
def RegularDomain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (V : Set M) : Prop :=
  IsOpen V ∧ IsConnected V ∧ IsCompact (closure V) ∧ (closure V)ᶜ.Nonempty ∧
    ∃ (ρ : M → ℝ) (t : ℝ) (x : M), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ ρ ∧
      RegularValue E ρ univ t ∧ V = connectedComponentIn {y | t < ρ y} x

/-- The first sentence of the proof of Lemma 2.1. Keep a point outside
the closure of the auxiliary domain by cutting off away from that point. -/
theorem exists_regular_domain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℂ E] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    (hc : IsConnected Ω) (hk : IsCompact (closure Ω)) (hp : (closure Ω)ᶜ.Nonempty) :
    ∃ V, closure Ω ⊆ V ∧ RegularDomain E V := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  obtain ⟨p,hp⟩ := hp
  obtain ⟨ρ,hs,hr,hin,h₁,_⟩ := Primitive.cutoff_inside (E := E) hk
    (isClosed_singleton : IsClosed ({p} : Set M)).isOpen_compl
    (fun x hx h => hp ((show x = p from h) ▸ hx))
  obtain ⟨t,⟨ht,hlt⟩,hreg⟩ := (regular_dense isOpen_univ hs.contMDiffOn).inter_open_nonempty
    (Ioo 0 1) isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  let S := {y | t < ρ y}
  have ho : IsOpen S := isOpen_lt continuous_const hs.continuous
  have hm : closure Ω ⊆ S := fun x hx => hlt.trans_eq ((h₁ x hx).self_of_nhds).symm
  obtain ⟨x,hx⟩ := hc.closure.nonempty
  let V := connectedComponentIn S x
  have hcl : closure V ⊆ tsupport ρ := by
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro z hz
    exact subset_tsupport ρ (ht.trans (connectedComponentIn_subset S x hz)).ne'
  exact ⟨V,hc.closure.isPreconnected.subset_connectedComponentIn hx hm,ho.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hm hx),hr.of_isClosed_subset isClosed_closure hcl,
    ⟨p,fun h => hin (hcl h) rfl⟩,ρ,t,x,hs,hreg,rfl⟩

end Container


section Gradient
variable {F B : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (S : Submodule ℝ (F × B))

/-- The ambient spaces for functions and differentials may be taken
to be the respective L² spaces on X, using extension by zero. -/
def WeakPoisson (b : F) (u : F × B) : Prop :=
  u ∈ S ∧ ∀ v ∈ S, ⟪u.2,v.2⟫_ℝ = -⟪b,v.1⟫_ℝ

/-- The norm estimate passes from the test pairs to their closure. -/
theorem poincare_closure {C : ℝ} (h : ∀ v ∈ S, ‖v.1‖ ≤ C * ‖v.2‖) :
    ∀ v ∈ S.topologicalClosure, ‖v.1‖ ≤ C * ‖v.2‖ := by
  exact closure_minimal (fun v hv => h v hv)
    (isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm))

/-- Poincaré's estimate makes the full norm bounded by the gradient
norm. In particular the gradient projection has closed range. -/
theorem gradient_antilipschitz {C : ℝ} (h : ∀ v ∈ S, ‖v.1‖ ≤ C * ‖v.2‖) :
    AntilipschitzWith ⟨max C 1, le_max_of_le_right zero_le_one⟩
      ((LinearMap.snd ℝ F B).comp S.subtype) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← Submodule.norm_coe (x - y),Prod.norm_def]
  let z := x - y
  change max ‖z.val.1‖ ‖z.val.2‖ ≤ max C 1 * ‖z.val.2‖
  exact max_le ((h _ z.property).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))


/-- Riesz representation on the closed space of gradients. Both
completeness for the energy norm and continuity of the load follow
from the transferred Poincaré inequality. -/
theorem weak_poisson_of_poincare [CompleteSpace F] [CompleteSpace B]
    (hs : IsClosed (S : Set (F × B))) {C : ℝ}
    (h : ∀ v ∈ S, ‖v.1‖ ≤ C * ‖v.2‖) (b : F) : ∃! u, WeakPoisson S b u := by
  let : CompleteSpace S := hs.completeSpace_coe
  let grad := (LinearMap.snd ℝ F B).comp S.subtype
  have hanti := gradient_antilipschitz S h
  have hclosed : IsClosed (grad.range : Set B) :=
    hanti.isClosed_range ((ContinuousLinearMap.snd ℝ F B).comp S.subtypeL).uniformContinuous
  let : CompleteSpace grad.range := hclosed.completeSpace_coe
  let e := LinearEquiv.ofInjective grad hanti.injective
  let val := ((LinearMap.fst ℝ F B).comp S.subtype).comp e.symm.toLinearMap
  have bound : ∀ z, ‖val z‖ ≤ C * ‖z‖ := by
    intro z
    have hz := h _ (e.symm z).property
    change ‖val z‖ ≤ C * ‖grad (e.symm z)‖ at hz
    rwa [LinearEquiv.ofInjective_symm_apply,Submodule.norm_coe] at hz
  let load := (innerSL ℝ b).comp (val.mkContinuous C bound)
  have he (x : S) : load (e x) = ⟪b,x.val.1⟫_ℝ := by
    change ⟪b,(e.symm (e x)).val.1⟫_ℝ = _
    rw [e.symm_apply_apply]
  obtain ⟨w,hw,huniq⟩ := weak_dirichlet load
  let x := e.symm w
  refine ⟨x.val,⟨x.property,?_⟩,?_⟩
  · intro y hy
    let v : S := ⟨y,hy⟩
    change ⟪e x,e v⟫_ℝ = -⟪b,v.val.1⟫_ℝ
    rw [show e x = w from e.apply_symm_apply w,hw,he]
  · rintro y ⟨hy,hweak⟩
    let v : S := ⟨y,hy⟩
    have hv : e v = w := by
      apply huniq
      intro z
      obtain ⟨a,rfl⟩ := e.surjective z
      rw [he]
      exact hweak _ a.property
    exact congrArg Subtype.val (e.injective (hv.trans (e.apply_symm_apply w).symm))

end Gradient

section Domain
open MeasureTheory
variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

/-- Compactly supported smooth test functions on the ambient manifold. -/
def smoothTests (M : Type) [TopologicalSpace M] [ChartedSpace E M] :
    Submodule ℝ C^∞⟮𝓘(ℝ,E), M; 𝓘(ℝ), ℝ⟯ where
  carrier := {f | HasCompactSupport (f : M → ℝ)}
  add_mem' := by intro f g hf hg; exact HasCompactSupport.add hf hg
  zero_mem' := by change IsCompact (tsupport (0 : M → ℝ)); simp
  smul_mem' := by
    intro c f hf
    exact HasCompactSupport.smul_left (f := fun _ => c) hf

/-- Test functions supported in the domain, already extended by zero. -/
def testsIn (Ω : Set M) : Submodule ℝ (smoothTests E M) where
  carrier := {f | tsupport (f.val : M → ℝ) ⊆ Ω}
  zero_mem' := by change tsupport (0 : M → ℝ) ⊆ Ω; simp
  add_mem' := by
    intro f g hf hg
    exact (tsupport_add f.val g.val).trans (union_subset hf hg)
  smul_mem' := by
    intro c f hf
    exact (tsupport_smul_subset_right (fun _ => c) f.val).trans hf

variable {E} in
theorem test_memLp (f : smoothTests E M) : MemLp (f.val : M → ℝ) 2 μ :=
  f.val.contMDiff.continuous.memLp_of_hasCompactSupport f.property

variable {E} in
def testInclusion : smoothTests E M →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (test_memLp μ f).toLp _
  map_add' f g := (test_memLp μ f).toLp_add (test_memLp μ g)
  map_smul' c f := (test_memLp μ f).toLp_const_smul c

variable {E} {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (d : smoothTests E M →ₗ[ℝ] B)

/-- The Dirichlet space as the closure of the test pairs in L² of
functions and L² of real one-forms. The map d realizes the differential. -/
def dirichletGraph (Ω : Set M) :=
  ((testsIn E Ω).map ((testInclusion μ).prod d)).topologicalClosure

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Only the usual smooth-domain estimate on compactly supported tests
is needed, with a domain-dependent constant. -/
def SmoothPoincare : Prop :=
  ∀ V : Set M, RegularDomain E V → ∃ C : ℝ, ∀ u ∈ testsIn E V,
    ‖testInclusion μ u‖ ≤ C * ‖d u‖

variable {Ω : Set M}

theorem poincare_zero_extension (hp : SmoothPoincare μ d)
    (hc : IsConnected Ω) (hk : IsCompact (closure Ω)) (he : (closure Ω)ᶜ.Nonempty) :
    ∃ C : ℝ, ∀ v ∈ dirichletGraph μ d Ω, ‖v.1‖ ≤ C * ‖v.2‖ := by
  obtain ⟨V,hv,hd⟩ := exists_regular_domain E hc hk he
  obtain ⟨C,hC⟩ := hp V hd
  refine ⟨C,poincare_closure _ ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hC u (show tsupport (u.val : M → ℝ) ⊆ V from
    Set.Subset.trans hu (subset_closure.trans hv))

/-- Existence and uniqueness in Lemma 2.1. The ambient L² right hand
side can be obtained by extending the given right hand side by zero. -/
theorem lemma_2_1_v7 [CompleteSpace B] (hp : SmoothPoincare μ d)
    (hc : IsConnected Ω) (hk : IsCompact (closure Ω)) (he : (closure Ω)ᶜ.Nonempty)
    (b : Lp ℝ 2 μ) : ∃! u, WeakPoisson (dirichletGraph μ d Ω) b u := by
  obtain ⟨C,hC⟩ := poincare_zero_extension μ d hp hc hk he
  exact weak_poisson_of_poincare _ (Submodule.isClosed_topologicalClosure _) hC b

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The load only sees the restriction of b to Ω. This is the integral
on the right hand side of the weak equation of Lemma 2.1. -/
theorem test_inner (hΩ : MeasurableSet Ω) (b : Lp ℝ 2 μ)
    {u : smoothTests E M} (hu : u ∈ testsIn E Ω) :
    ⟪b,testInclusion μ u⟫_ℝ = ∫ x in Ω, b x * u.val x ∂μ := by
  rw [L2.inner_def,← integral_indicator hΩ]
  apply integral_congr_ae
  filter_upwards [(test_memLp μ u).coeFn_toLp] with x hx
  change ⟪b x,((test_memLp μ u).toLp _) x⟫_ℝ = _
  rw [hx,Real.inner_apply]
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h]
  · have he : u.val x = 0 := by
      by_contra hn
      exact h (hu (subset_tsupport u.val hn))
    rw [indicator_of_notMem h,he,mul_zero]

/-- Density of smooth tests in the graph norm allows one to check the
weak equation against precisely the compactly supported test functions. -/
theorem weak_poisson_iff_tests (hΩ : MeasurableSet Ω) (b : Lp ℝ 2 μ) (u : Lp ℝ 2 μ × B) :
    WeakPoisson (dirichletGraph μ d Ω) b u ↔ u ∈ dirichletGraph μ d Ω ∧
      ∀ v ∈ testsIn E Ω, ⟪u.2,d v⟫_ℝ = -(∫ x in Ω, b x * v.val x ∂μ) := by
  constructor
  · rintro ⟨hu,he⟩
    refine ⟨hu,fun v hv => ?_⟩
    rw [← test_inner μ hΩ b hv]
    exact he ((testInclusion μ v,d v)) (subset_closure (show
      (testInclusion μ v,d v) ∈ (testsIn E Ω).map ((testInclusion μ).prod d) from
        ⟨v,hv,rfl⟩))
  · rintro ⟨hu,he⟩
    refine ⟨hu,?_⟩
    apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_snd)
      (continuous_const.inner continuous_fst).neg)
    rintro _ ⟨v,hv,rfl⟩
    change ⟪u.2,d v⟫_ℝ = -⟪b,testInclusion μ v⟫_ℝ
    rw [test_inner μ hΩ b hv,he _ hv]

end Domain


section TestDifferential
open MeasureTheory

variable {M E R : Type} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (frame : M → R →L[ℝ] E)

/-- Components of the gradient in a tangent frame written in chart
coordinates. To interpret the scalar product in the integral as the
Riemannian one, use a measurable orthonormal frame. -/
def gradientField (u : smoothTests E M) (x : M) : R :=
  (InnerProductSpace.toDual ℝ R).symm ((diff E u.val x).comp (frame x))

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
private theorem gradientField_add (u v : smoothTests E M) :
    gradientField frame (u + v) = gradientField frame u + gradientField frame v := by
  funext x
  have hu := (Coordinates.smooth_pull (u.val.contMDiff x)).differentiableAt (by simp)
  have hv := (Coordinates.smooth_pull (v.val.contMDiff x)).differentiableAt (by simp)
  have he : diff E (u + v).val x = diff E u.val x + diff E v.val x :=
    fderiv_add hu hv
  simp only [Pi.add_apply,gradientField,he,ContinuousLinearMap.add_comp,map_add]

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
private theorem gradientField_smul (c : ℝ) (u : smoothTests E M) :
    gradientField frame (c • u) = c • gradientField frame u := by
  funext x
  have hu := (Coordinates.smooth_pull (u.val.contMDiff x)).differentiableAt (by simp)
  have he : diff E (c • u).val x = c • diff E u.val x :=
    (hu.hasFDerivAt.const_smul c).fderiv
  simp only [Pi.smul_apply,gradientField,he,ContinuousLinearMap.smul_comp,map_smul]

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
private theorem gradientField_off {Ω : Set M} {v : smoothTests E M} (hv : v ∈ testsIn E Ω)
    (x : M) (hx : x ∉ Ω) : gradientField frame v x = 0 := by
  have hh : x ∉ tsupport (v.val : M → ℝ) := fun h => hx (hv h)
  let e := chartAt E x
  have hxe : x ∈ e.source := mem_chart_source E x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hxe] using (e.continuousAt_symm (e.map_source hxe)).tendsto
  have he : localFn E v.val x =ᶠ[𝓝 (e x)] fun _ => (0 : ℝ) :=
    ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hh)
  have hd : diff E v.val x = 0 := by
    unfold diff
    rw [he.fderiv_eq,fderiv_const_apply]
  simp [gradientField,hd]

/-- The test differential as an L² field, once the coordinate
realization is known to be measurable and square integrable. -/
def testGradient (hL : ∀ u, MemLp (gradientField frame u) 2 μ) :
    smoothTests E M →ₗ[ℝ] Lp R 2 μ where
  toFun u := (hL u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(hL (u + v)).coeFn_toLp,
      Lp.coeFn_add ((hL u).toLp _) ((hL v).toLp _),(hL u).coeFn_toLp,(hL v).coeFn_toLp]
      with x hx hsum hu hv
    rw [hx,hsum,Pi.add_apply,hu,hv,gradientField_add]
    rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(hL (c • u)).coeFn_toLp,Lp.coeFn_smul c ((hL u).toLp _),
      (hL u).coeFn_toLp] with x hx hsm hu
    simp only [RingHom.id_apply]
    rw [hx,hsm,Pi.smul_apply,hu,gradientField_smul]
    rfl

/-- Both sides of the weak equation of Lemma 2.1 as integrals over Ω
in a frame, with the sign of the Laplacian in v7. -/
theorem weak_poisson_iff_integral (hL : ∀ u, MemLp (gradientField frame u) 2 μ)
    {Ω : Set M} (hΩ : MeasurableSet Ω)
    (b : Lp ℝ 2 μ) (u : Lp ℝ 2 μ × Lp R 2 μ) :
    WeakPoisson (dirichletGraph μ (testGradient frame hL) Ω) b u ↔
      u ∈ dirichletGraph μ (testGradient frame hL) Ω ∧
      ∀ v ∈ testsIn E Ω, (∫ x in Ω, ⟪u.2 x,gradientField frame v x⟫_ℝ ∂μ) =
        -(∫ x in Ω, b x * v.val x ∂μ) := by
  rw [weak_poisson_iff_tests μ _ hΩ]
  apply and_congr_right
  intro _
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have he : ⟪u.2,testGradient frame hL v⟫_ℝ =
      ∫ x in Ω, ⟪u.2 x,gradientField frame v x⟫_ℝ ∂μ := by
    rw [L2.inner_def,← integral_indicator hΩ]
    apply integral_congr_ae
    filter_upwards [(hL v).coeFn_toLp] with x hx
    change ⟪u.2 x,((hL v).toLp _) x⟫_ℝ = _
    rw [hx]
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,gradientField_off frame hv x h,inner_zero_right]
  rw [he]

/-- Lemma 2.1 with the load assumed square integrable only on Ω.
The field b may have arbitrary values outside the domain. -/
theorem lemma_2_1_integral [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (hL : ∀ v, MemLp (gradientField frame v) 2 μ)
    (hp : SmoothPoincare μ (testGradient frame hL))
    {Ω : Set M} (ho : IsOpen Ω) (hc : IsConnected Ω) (hk : IsCompact (closure Ω))
    (he : (closure Ω)ᶜ.Nonempty) {b : M → ℝ} (hb : MemLp b 2 (μ.restrict Ω)) :
    ∃! u : Lp ℝ 2 μ × Lp R 2 μ,
      u ∈ dirichletGraph μ (testGradient frame hL) Ω ∧
      ∀ v ∈ testsIn E Ω, (∫ x in Ω, ⟪u.2 x,gradientField frame v x⟫_ℝ ∂μ) =
        -(∫ x in Ω, b x * v.val x ∂μ) := by
  have hΩ := ho.measurableSet
  have h0 : MemLp (Ω.indicator b) 2 μ :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hb
  have eq (v : smoothTests E M) :
      (∫ x in Ω, b x * v.val x ∂μ) = ∫ x in Ω, h0.toLp _ x * v.val x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h0.coeFn_toLp,ae_restrict_mem hΩ] with x hx h
    rw [hx,indicator_of_mem h]
  simp_rw [eq,← weak_poisson_iff_integral frame hL hΩ]
  exact lemma_2_1_v7 μ _ hp hc hk he _

end TestDifferential


open MeasureTheory ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf Exterior

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (Ω : TopologicalSpace.Opens X) {A : Atlas Ω} (h : A.Pure n)
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- A smooth representative of an L² function on the open domain Ω.
The ambient zero extension is not required to be smooth across its boundary. -/
def SmoothRepresentative (b : Lp ℝ 2 μ) (f : Ω → ℝ) : Prop :=
  letI := h.charted
  ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f ∧ ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, b x = f ⟨x,hx⟩

/-- The interior regularity implication cited in the last sentence of
Lemma 2.1, separated from existence of a weak solution. -/
def InteriorRegularity (S : Submodule ℝ (Lp ℝ 2 μ × B)) : Prop :=
  ∀ b, (∃ f, SmoothRepresentative μ Ω h b f) →
    ∀ u, WeakPoisson S b u → ∃ g, SmoothRepresentative μ Ω h u.1 g

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem SmoothRepresentative.smul {b : Lp ℝ 2 μ} {f : Ω → ℝ}
    (hf : SmoothRepresentative μ Ω h b f) (c : ℝ) :
    SmoothRepresentative μ Ω h (c • b) (c • f) := by
  let := h.charted
  refine ⟨contMDiff_const.mul hf.1,?_⟩
  filter_upwards [hf.2,Lp.coeFn_smul c b] with x hx he
  intro hΩ
  rw [he,Pi.smul_apply,hx hΩ]
  rfl

variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [CompleteSpace B] (grad : smoothTests (H n) X →ₗ[ℝ] B)

/-- Apply the variational theorem with the right hand side
2Λ(iΘ) of (2.10). The smooth trace is given in the normalization
iΘ/(2π) of Reference.curvature. -/
theorem smooth_poisson (hp : SmoothPoincare μ grad)
    (hc : IsConnected (Ω : Set X)) (hk : IsCompact (closure (Ω : Set X)))
    (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : InteriorRegularity μ Ω h (dirichletGraph μ grad Ω))
    (t : Lp ℝ 2 μ) (ht : ∃ f, SmoothRepresentative μ Ω h t f) :
    ∃ u f, WeakPoisson (dirichletGraph μ grad Ω)
      ((2 : ℝ) • ((2 * Real.pi) • t)) u ∧ SmoothRepresentative μ Ω h u.1 f := by
  obtain ⟨f,hf⟩ := ht
  obtain ⟨u,hu,_⟩ := lemma_2_1_v7 μ grad hp hc hk he ((2 : ℝ) • ((2 * Real.pi) • t))
  obtain ⟨g,hg⟩ := hr _ ⟨_,((hf.smul μ Ω h (2 * Real.pi)).smul μ Ω h 2)⟩ u hu
  exact ⟨u,g,hu,hg⟩


variable {I : Type} {U : I → Set Ω} {Y : Set Ω}
    {E ι D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι]
    [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] Lp ℝ 2 μ} {W : ι → E →ₗ[ℝ] E}
    {P : ι → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ} (M : HessianPartition D W)

variable {Energy : ι → Type*} [∀ j, NormedAddCommGroup (Energy j)]
    [∀ j, InnerProductSpace ℝ (Energy j)]

/-- Theorem 1.1 with the Poisson solution constructed by Lemma 2.1.
The geometric inputs include the test differential and its smooth-domain
Poincaré bound, interior regularity, the integral identities (2.9), and
the local Dirichlet data for smooth weak solutions. -/
theorem theorem_1_1_of_poisson
    (hpc : SmoothPoincare μ grad) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty)
    (hr : InteriorRegularity μ Ω h (dirichletGraph μ grad Ω))
    (hk : IsCompact Y) (hy : IsConnected Y) (cover : ∀ x : Ω, ∃ i, x ∈ U i)
    (J : Submodule ℝ (Ω → Piece (H n) 2)) (d : J →ₗ[ℝ] D)
    (hinj : Function.Injective d) (hT : Continuous T)
    (hw : ∀ j x y, ⟪W j x,y⟫_ℝ = ⟪x,W j y⟫_ℝ)
    (hp : ∀ j x y, ⟪P j x,y⟫_ℝ = ⟪x,P j y⟫_ℝ)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (ht : ∀ j z, T (W j z) = P j (T z))
    (err : B → ι → ℝ) (hδ : ∀ z, ∑ j, err z j = 0) (q : ℝ) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
      (_D : Equations Y L) (g : Reference L) (hg : g.curvature cover ∈ J)
      (a : E), M.into a = d ⟨g.curvature cover,hg⟩ →
    (∃ b, SmoothRepresentative μ Ω h (T a) b) →
    square T ((2 * Real.pi) • a) = (2 * Real.pi) ^ 2 * q →
    (∀ u : Ω → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u →
      ∀ (hu : levi (H n) u ∈ J) (z : E), M.into z = d ⟨levi (H n) u,hu⟩ →
        mixed T ((2 * Real.pi) • a) z = 0) →
    (∀ u f, WeakPoisson (dirichletGraph μ grad Ω) ((2 : ℝ) • T ((2 * Real.pi) • a)) u →
      SmoothRepresentative μ Ω h u.1 f →
      ∃ (hreg : levi (H n) f ∈ J) (ex : ∀ j, LocalDirichlet (Energy j) T (W j) (P j)
        ((M.weight j).comp M.into) (M.weight j (d ⟨levi (H n) f,hreg⟩)) (err u.2 j)),
        ∀ j, (4 * Real.pi) • P j (ex j).rhs = (2 : ℝ) • P j (T ((2 * Real.pi) • a))) →
    q ≤ 0 ∧ (q = 0 ↔ Nonempty (UnitaryFrames L)) ∧
      (q = 0 → (𝓝ˢ Y).HasBasis (fun O : Set Ω => IsOpen O ∧ IsConnected O ∧ Y ⊆ O ∧
        IsCompact (closure O) ∧ IsCompact (frontier O) ∧
        SmoothHypersurface A (frontier O) ∧ LeviLeaf.Flat A (frontier O)) id) := by
  let := h.charted
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  intro L e g hg a ha hs hq hm hloc
  obtain ⟨u,f,hu,hf⟩ := smooth_poisson μ Ω h grad hpc hc hkΩ he hr (T a) hs
  rw [← map_smul] at hu
  obtain ⟨hreg,ex,heq⟩ := hloc u f hu hf
  obtain ⟨h₁,h₂,_,h₃⟩ := theorem_1_1_v7 M h hk hy cover J d hinj hT hw hp hP ht (err u.2) LinearMap.id (hδ u.2) q
    e g f hf.1 hg hreg a ha hq hm ex heq
  exact ⟨h₁,h₂,h₃⟩

end DivisorNeighborhoods.Trace
