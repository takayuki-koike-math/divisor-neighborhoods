module

public import Bridges.TraceLaplacianProofV7

/-!
# Zero extension in Lemma 2.1 and boundary values in Lemma 2.3

If a smooth representative were nonzero at the boundary, a cutoff
reciprocal would produce the characteristic function locally. Green's
identity on the Dirichlet graph makes this function weakly harmonic
across the boundary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

open Coefficients Forms

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame m Z)
    {S : Set X}

open CutoffField

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem cut_in_graph (g : smoothTests (H n) X)
    {b : Lp ℝ 2 μ} {v : Lp Z 2 μ}
    (h : (b,v) ∈ dirichletGraph μ F.grad S) :
    ((CutoffField.scalar μ ℝ g.val.contMDiff.continuous g.property).mul b,
      (CutoffField.scalar μ Z g.val.contMDiff.continuous g.property).mul v + (F.firstField g).mul b) ∈
      dirichletGraph μ F.grad S := by
  let a := CutoffField.scalar μ ℝ g.val.contMDiff.continuous g.property
  let c := CutoffField.scalar μ Z g.val.contMDiff.continuous g.property
  let p := fun w : Lp ℝ 2 μ × Lp Z 2 μ => (a.mul w.1,c.mul w.2 + (F.firstField g).mul w.1)
  have hp : Continuous p :=
    (a.mul.continuous.comp continuous_fst).prodMk
      ((c.mul.continuous.comp continuous_snd).add ((F.firstField g).mul.continuous.comp continuous_fst))
  change p (b,v) ∈ dirichletGraph μ F.grad S
  apply Set.MapsTo.closure _ hp h
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨testProduct g t,tsupport_mul_subset_right.trans ht,?_⟩
  apply Prod.ext
  · change testInclusion μ (testProduct g t) = a.mul (testInclusion μ t)
    apply Lp.ext
    filter_upwards [(test_memLp μ (testProduct g t)).coeFn_toLp,a.ae (testInclusion μ t),
      (test_memLp μ t).coeFn_toLp] with x hx hy ht
    rw [hy]
    change ((test_memLp μ (testProduct g t)).toLp _) x =
      g.val x * ((test_memLp μ t).toLp _) x
    rw [hx,ht]
    rfl
  · change F.grad (testProduct g t) = c.mul (F.grad t) + (F.firstField g).mul (testInclusion μ t)
    apply Lp.ext
    filter_upwards [F.grad_ae (testProduct g t),Lp.coeFn_add (c.mul (F.grad t))
      ((F.firstField g).mul (testInclusion μ t)),c.ae (F.grad t),F.grad_ae t,F.first_ae g t]
      with x hx he h₁ h₂ h₃
    rw [hx,he,Pi.add_apply,h₁,h₂,h₃,gradient_product]
    rfl

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem scalar_exterior (ho : IsOpen S) {b : Lp ℝ 2 μ} {v : Lp Z 2 μ}
    (h : (b,v) ∈ dirichletGraph μ F.grad S) : ∀ᵐ x ∂μ, x ∉ S → b x = 0 := by
  have hm := (Lp.memLp b).indicator ho.measurableSet.compl.nullMeasurableSet
  let z := hm.toLp _
  have hz : ⇑z =ᵐ[μ] Sᶜ.indicator (⇑b) := hm.coeFn_toLp
  obtain ⟨hzs,hproj⟩ := trace_projection Sᶜ b z hz
  have hsub : (dirichletGraph μ F.grad S : Set (Lp ℝ 2 μ × Lp Z 2 μ)) ⊆
      {w | ⟪w.1,z⟫_ℝ = 0} := by
    apply closure_minimal _ (isClosed_eq (continuous_fst.inner continuous_const) continuous_const)
    rintro _ ⟨t,ht,rfl⟩
    change ⟪testInclusion μ t,z⟫_ℝ = 0
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hz,(test_memLp μ t).coeFn_toLp] with x hx h'
    change ⟪(test_memLp μ t).toLp _ x,z x⟫_ℝ = 0
    rw [h',hx]
    by_cases hs : x ∈ S
    · rw [indicator_of_notMem (show x ∉ Sᶜ from not_not.mpr hs),inner_zero_right]
    have ht' : x ∉ tsupport (t.val : X → ℝ) := fun hx => hs (ht hx)
    rw [(notMem_tsupport_iff_eventuallyEq.mp ht').self_of_nhds,Pi.zero_apply,inner_zero_left]
  have hzero : ⟪z,z⟫_ℝ = 0 := (hproj z hzs).symm.trans (hsub h)
  rw [inner_self_eq_zero.mp hzero] at hz
  filter_upwards [hz,Lp.coeFn_zero ℝ 2 μ] with x hx h'
  intro hS
  rw [h',indicator_of_mem (show x ∈ Sᶜ from hS)] at hx
  exact hx.symm

/-- In the model of Lemma 2.1 the scalar on the domain determines the
whole Dirichlet pair, including its zero-extended weak gradient. -/
theorem graph_eq_of_ae (ho : IsOpen S)
    {u v : Lp ℝ 2 μ × Lp Z 2 μ} (hu : u ∈ dirichletGraph μ F.grad S)
    (hv : v ∈ dirichletGraph μ F.grad S)
    (he : ∀ᵐ x ∂μ.restrict S, u.1 x = v.1 x) : u = v := by
  have hb : u.1 = v.1 := by
    apply Lp.ext
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he,
      scalar_exterior F ho (b := u.1) (v := u.2) hu,scalar_exterior F ho (b := v.1) (v := v.2) hv]
      with x hx ha hb
    by_cases h : x ∈ S
    · exact hx h
    · exact (ha h).trans (hb h).symm
  have hw := (dirichletGraph μ F.grad S).sub_mem hu hv
  change (u.1 - v.1,u.2 - v.2) ∈ dirichletGraph μ F.grad S at hw
  rw [hb,sub_self] at hw
  have hz : ∀ᵐ x ∂μ, x ∈ S → (0 : Lp ℝ 2 μ) x = (0 : smoothTests (H n) X).val x := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    exact fun _ => hx
  have h := gradient_interior F ho hw 0 hz
  have ha := F.grad_ae 0
  rw [map_zero] at ha
  refine Prod.ext hb (sub_eq_zero.mp ?_)
  apply Lp.ext
  filter_upwards [h,gradient_exterior F ho hw,ha,Lp.coeFn_zero Z 2 μ] with x hi he ha hz
  by_cases h : x ∈ S
  · exact (hi h).trans ha.symm
  · exact (he h).trans hz.symm

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
private theorem gradient_constant (t : smoothTests (H n) X) {x : X} {a : ℝ}
    (hx : ∀ᶠ y in 𝓝 x, t.val y = a) : gradientField F.frame t x = 0 := by
  have e : localFn (H n) t.val x =ᶠ[𝓝 (chartAt (H n) x x)] fun _ => a :=
    Coordinates.pull_eventually (H n) x hx
  simp [gradientField,diff,e.fderiv_eq]

/-- The product with a local reciprocal of a smooth representative has
zero weak gradient in W, on both sides of the boundary. -/
theorem harmonic_cut (ho : IsOpen S) {b : Lp ℝ 2 μ} {v : Lp Z 2 μ}
    (h : (b,v) ∈ dirichletGraph μ F.grad S) (u g : smoothTests (H n) X)
    (he : ∀ᵐ x ∂μ, x ∈ S → b x = u.val x) (W : TopologicalSpace.Opens X)
    (hg : ∀ x ∈ W, g.val x * u.val x = 1) :
    ∃ a : Lp ℝ 2 μ, (∀ᵐ x ∂μ, x ∈ W → a x = S.indicator (fun _ => (1 : ℝ)) x) ∧
      ∀ t ∈ testsIn (H n) (W : Set X), ⟪a,MetricFrame.laplaceTest m t⟫_ℝ = 0 := by
  let c := CutoffField.scalar μ ℝ g.val.contMDiff.continuous g.property
  let a := c.mul b
  let w := (CutoffField.scalar μ Z g.val.contMDiff.continuous g.property).mul v +
    (F.firstField g).mul b
  have h' : (a,w) ∈ dirichletGraph μ F.grad S := cut_in_graph F g h
  have ha : ∀ᵐ x ∂μ, x ∈ S → a x = (testProduct g u).val x := by
    filter_upwards [he,c.ae b] with x hx hmul
    intro hs
    change c.mul b x = _
    rw [hmul,hx hs]
    rfl
  refine ⟨a,?_,?_⟩
  · filter_upwards [ha,scalar_exterior F ho h'] with x hx h0
    intro hw
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs,hx hs]
      exact hg x hw
    rw [indicator_of_notMem hs,h0 hs]
  intro t ht
  have hw : ⟪w,F.grad t⟫_ℝ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [gradient_exterior F ho h',gradient_interior F ho h' (testProduct g u) ha,
      F.grad_ae t] with x h₀ h₁ ht'
    rw [ht',Pi.zero_apply]
    by_cases hx : x ∈ W
    · by_cases hs : x ∈ S
      · have hc : ∀ᶠ y in 𝓝 x, (testProduct g u).val y = 1 :=
          (W.isOpen.eventually_mem hx).mono (fun y hy => hg y hy)
        rw [h₁ hs,gradient_constant F _ hc,inner_zero_left]
      rw [h₀ hs,inner_zero_left]
    have hs : x ∉ tsupport (t.val : X → ℝ) := fun hts => hx (ht hts)
    rw [gradient_constant F t (a := 0) (notMem_tsupport_iff_eventuallyEq.mp hs),inner_zero_right]
  have heq : ⟪w,F.grad t⟫_ℝ = -⟪a,MetricFrame.laplaceTest m t⟫_ℝ :=
    F.green_graph (Ω := ⟨S,ho⟩) (u := (a,w)) h' t
  exact neg_eq_zero.mp (heq.symm.trans hw)

end DivisorNeighborhoods.Trace.Tensor
