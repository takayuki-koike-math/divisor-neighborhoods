module

public import Bridges.TraceTestLimitV7

/-!
# Finite Dirichlet problems and their representatives in Lemma 2.3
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

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]
    {κ : Kahler.Form (H n) Ω}
variable [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {ι : Type*} [Fintype ι] {V₀ : ι → Set X} {w : LocalWeights n Ω V₀} {j : ι}
    {U : Set X} {P : SteinPotential n U} {rhs : Lp ℝ 2 μ}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {grad : smoothTests (H n) X →ₗ[ℝ] Z}

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X] in
/-- The continuous inclusion of the local energy space in L²
recovers the scalar component of each element of the closed graph. -/
theorem function_of_gradient
    {J : localGradients grad U →L[ℝ] Lp ℝ 2 μ}
    (hJ : ∀ t, J (localTest grad U t) = testInclusion μ t.val)
    {b : Lp ℝ 2 μ} {v : localGradients grad U}
    (hv : (b,v.val) ∈ dirichletGraph μ grad U) : J v = b := by
  let G := dirichletGraph μ grad U
  let d : G → localGradients grad U :=
    fun x => ⟨x.val.2,localGradients.member grad U x.property⟩
  have hd : Continuous d := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  let p := fun t : testsIn (H n) U => (testInclusion μ t.val,grad t.val)
  have hp (t) : p t ∈ G := subset_closure
    (show p t ∈ (testsIn (H n) U).map ((testInclusion μ).prod grad) from ⟨_,t.property,rfl⟩)
  let q := fun t => (⟨p t,hp t⟩ : G)
  have h : DenseRange q := by
    intro x
    rw [Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
    apply closure_mono _ (show x.val ∈ closure
      (↑((testsIn (H n) U).map ((testInclusion μ).prod grad)) : Set (Lp ℝ 2 μ × Z)) from x.property)
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,mem_range_self (f := q) ⟨t,ht⟩,rfl⟩
  have e : (fun x => J (d x)) = (fun x : G => x.val.1) :=
    h.equalizer (J.continuous.comp hd) (continuous_fst.comp continuous_subtypeVal)
      (funext fun t => hJ t)
  exact congrFun e ⟨_,hv⟩

omit [T2Space X] in
/-- Extension by zero in Lemma 2.3. Recovering the scalar with J puts
the pair in the closed Dirichlet graph of the sublevel itself. -/
theorem sublevel_graph {J : localGradients grad U →L[ℝ] Lp ℝ 2 μ}
    (hJ : ∀ t, J (localTest grad U t) = testInclusion μ t.val)
    {k : ℕ} (v : P.space (localTest grad U) k) :
    (J v.val,v.val.val) ∈ dirichletGraph μ grad (P.sublevel k) := by
  let p : localGradients grad U → Lp ℝ 2 μ × Z := fun x => (J x,x.val)
  have hp : Continuous p := J.continuous.prodMk continuous_subtypeVal
  suffices (P.space (localTest grad U) k : Set (localGradients grad U)) ⊆
      p ⁻¹' (dirichletGraph μ grad (P.sublevel k) : Set (Lp ℝ 2 μ × Z)) from this v.property
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage hp)
  rintro _ ⟨t,ht,rfl⟩
  change (J (localTest grad U t),grad t.val) ∈ dirichletGraph μ grad (P.sublevel k)
  rw [hJ]
  exact subset_closure (show (testInclusion μ t.val,grad t.val) ∈
    (testsIn (H n) (P.sublevel k)).map ((testInclusion μ).prod grad) from ⟨t.val,ht,rfl⟩)

/-- Boundary regularity for the finite Dirichlet problems, including the
identification of the smooth representative, and the Stokes data. -/
structure BoundaryProblems (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (κ : Kahler.Form (H n) Ω) (w : LocalWeights n Ω V₀) (j : ι) (U : Set X)
    (grad : smoothTests (H n) X →ₗ[ℝ] Z)
    (error : localGradients grad U →L[ℝ] localGradients grad U →L[ℝ] ℝ)
    (P : SteinPotential n U) (rhs : Lp ℝ 2 μ) where
  f : ∀ k (v : P.space (localTest grad U) k),
    OnSublevel μ P rhs (localTest grad U) k v → Ω → ℝ
  represents : ∀ k v hv (b : Lp ℝ 2 μ),
    (b,(v.val : localGradients grad U).val) ∈ dirichletGraph μ grad (P.sublevel k) →
    ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X), y.val ∈ P.sublevel k → b y.val = f k v hv y
  regular : ∀ k v hv, SmoothUpTo n (Subtype.val ⁻¹' P.sublevel k : Set Ω) (f k v hv)
  stokes : ∀ k v hv, Nonempty (SublevelStokes P k
    (∫ x in P.sublevel k, density κ (f k v hv) x ∂μ)
    (∫ x in P.sublevel k, w.φ j x * density κ (f k v hv) x ∂μ) (error v v))

/-- The intermediate statement also records the interior equation.
When the metric is restricted from X this follows by testing. -/
structure FiniteProblems (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (κ : Kahler.Form (H n) Ω) (w : LocalWeights n Ω V₀) (j : ι) (U : Set X)
    (grad : smoothTests (H n) X →ₗ[ℝ] Z)
    (error : localGradients grad U →L[ℝ] localGradients grad U →L[ℝ] ℝ)
    (P : SteinPotential n U) (rhs : Lp ℝ 2 μ)
    extends BoundaryProblems μ κ w j U grad error P rhs where
  equation : ∀ k v hv, ∀ᵐ x ∂μ, x ∈ P.sublevel k →
    extendScalar Ω (curvatureTrace κ.toBackground (levi (H n) (f k v hv))) x = rhs x

namespace FiniteProblems

variable {B : localGradients grad U →L[ℝ] localGradients grad U →L[ℝ] ℝ}
    (q : FiniteProblems μ κ w j U grad B P rhs)

include q in
theorem approximants (R : Reader κ) (hn : 2 ≤ n) (hi : U ⊆ Ω) (j₀ : ι)
    (J : localGradients grad U →L[ℝ] Lp ℝ 2 μ)
    (hJ : ∀ t, J (localTest grad U t) = testInclusion μ t.val) :
    Nonempty (Approximants μ R w j₀ j J B P rhs (localTest grad U)) := by
  have hK (k : ℕ) : closure (P.sublevel k) ⊆ Ω :=
    fun _ hx => hi (P.closed_sublevel k hx).1
  choose A hA using fun k v hv =>
    R.realize μ w j₀ j hn (P.sublevel_open k) (P.compactly_contained k).1
      (hK k) (q.regular k v hv) (q.equation k v hv)
  refine ⟨⟨A,?_,?_⟩⟩
  · intro k v hv
    obtain ⟨he,ht,hs,hw⟩ := hA k v hv
    refine ⟨?_,ht,?_⟩
    · filter_upwards [he] with x hx
      intro h
      rw [hx,indicator_of_notMem h]
    · rw [hs,hw]
      exact q.stokes k v hv
  · intro k v hv
    let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
    let : LocallyCompactSpace Ω := ChartedSpace.locallyCompactSpace (H n) Ω
    have hv' := q.represents k v hv (J v.val) (sublevel_graph hJ v)
    obtain ⟨g,hg,he,hd⟩ := (q.regular k v hv).extension
      ((P.sublevel_open k).preimage continuous_subtypeVal)
    refine ⟨g,hg,?_⟩
    have ha := (ae_restrict_iff_subtype Ω.isOpen.measurableSet).mp
      (ae_restrict_of_ae (hA k v hv).1)
    filter_upwards [ha,hv'] with y hy he'
    intro h
    refine ⟨?_,(he' h).trans (he h).symm⟩
    rw [hy,indicator_of_mem (show y.val ∈ P.sublevel k from h),
      Reader.hessian,dite_eq_left y.property]
    dsimp only
    rw [← hd h]
    rfl

end FiniteProblems

omit [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X] in
/-- The gradient recovers the cutoff product on U. Its Hessian agrees
with the Hessian of f wherever the weight is nonzero. -/
theorem cut_agrees [CompleteSpace Z] (R : Reader κ) (s : SteinCover n Ω) (j : s.ι)
    (Q : CutoffOperators s j μ grad)
    (hχ : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (s.χ j ∘ (Subtype.val : Ω → X)))
    {u : Lp ℝ 2 μ × Z} (hu : u ∈ dirichletGraph μ grad Ω)
    {f : Ω → ℝ} (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (he : ∀ᵐ x ∂μ, ∀ h : x ∈ Ω, u.1 x = f ⟨x,h⟩)
    {v : localGradients grad ((Ω : Set X) ∩ (s.V j : Set X))}
    (hv : v.val = (Q.cut u).2)
    (J : localGradients grad ((Ω : Set X) ∩ (s.V j : Set X)) →L[ℝ] Lp ℝ 2 μ)
    (hJ : ∀ t, J (localTest grad _ t) = testInclusion μ t.val) :
    ∃ (b : Ω → ℝ) (hb : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ b),
      Agrees R (Subtype.val ⁻¹' ((Ω : Set X) ∩ (s.V j : Set X)))
        (R.extend (hess b hb)) (J v) b hb ∧
      ∀ y : Ω, s.weights.φ j y.val ≠ 0 → R.value (hess b hb) y = R.value (hess f hf) y := by
  let b : Ω → ℝ := fun y => s.χ j y.val * f y
  have hb : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ b := hχ.mul hf
  refine ⟨b,hb,?_,?_⟩
  · have hval : J v = s.cutScalar j μ u.1 := function_of_gradient (b := (Q.cut u).1)
      hJ (by rw [hv]; exact Q.graph hu)
    rw [hval]
    have h : ∀ᵐ x ∂μ, ∀ hΩ : x ∈ Ω, s.cutScalar j μ u.1 x = b ⟨x,hΩ⟩ := by
      filter_upwards [he,s.cutScalar_ae j u.1] with x hx hc
      intro hΩ
      rw [hc,hx hΩ]
    filter_upwards [(ae_restrict_iff_subtype Ω.isOpen.measurableSet).mp
      (ae_restrict_of_ae h)] with y hy
    exact fun _ => ⟨dite_eq_left y.property,hy y.property⟩
  · intro y hy
    have hloc : b =ᶠ[𝓝 y] f := by
      filter_upwards [continuous_subtypeVal.continuousAt.eventually
        (s.one j y.val (subset_tsupport _ hy))] with z hz
      exact (congrArg (fun t => t * f z) hz).trans (one_mul _)
    have hlevi : levi (H n) b y = levi (H n) f y :=
      Connection.ddc_congr (Coordinates.pull_eventually (H n) y hloc)
    simp only [Reader.value,readAt,LinearMap.comp_apply,LinearMap.proj_apply,
      Submodule.subtype_apply,hess,hlevi]

end DivisorNeighborhoods.Trace.Tensor
