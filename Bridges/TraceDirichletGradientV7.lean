module

public import Bridges.TraceBoundaryProofV7

/-!
# The Dirichlet gradient of a smooth representative in Lemma 2.3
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
private theorem gradient_zero {v : Lp Z 2 μ} (ho : IsOpen S)
    (h : (0,v) ∈ dirichletGraph μ F.grad S) : v = 0 := by
  have e : (localGradients F.grad S : Set (Lp Z 2 μ)) ⊆
      {a | ⟪v,a⟫_ℝ = 0} := by
    apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    rintro _ ⟨t,rfl⟩
    change ⟪v,F.grad t.val⟫_ℝ = 0
    have he := F.green_graph (Ω := ⟨S,ho⟩) (u := (0,v)) h t.val
    simpa using he
  exact inner_self_eq_zero.mp (e (localGradients.member _ _ (u := (0,v)) h))

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
private theorem gradient_supported (t : smoothTests (H n) X) {x : X}
    (hx : x ∉ tsupport (t.val : X → ℝ)) : gradientField F.frame t x = 0 := by
  have e : localFn (H n) t.val x =ᶠ[𝓝 (chartAt (H n) x x)] fun _ => 0 :=
    Coordinates.pull_eventually (H n) x (notMem_tsupport_iff_eventuallyEq.mp hx)
  simp [gradientField,diff,e.fderiv_eq]

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
/-- The gradient of a zero-extended Dirichlet solution vanishes off the
open set, including on its boundary. No boundary measure estimate is used. -/
theorem gradient_exterior (ho : IsOpen S) {b : Lp ℝ 2 μ} {v : Lp Z 2 μ}
    (h : (b,v) ∈ dirichletGraph μ F.grad S) :
    ∀ᵐ x ∂μ, x ∉ S → v x = 0 := by
  have hm := (Lp.memLp v).indicator ho.measurableSet.compl.nullMeasurableSet
  let z := hm.toLp _
  have hz : ⇑z =ᵐ[μ] Sᶜ.indicator (⇑v) := hm.coeFn_toLp
  have e : (localGradients F.grad S : Set (Lp Z 2 μ)) ⊆
      {a | ⟪a,z⟫_ℝ = 0} := by
    apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    rintro _ ⟨t,rfl⟩
    change ⟪F.grad t.val,z⟫_ℝ = 0
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hz,F.grad_ae t.val] with x hx h'
    rw [hx,h']
    by_cases hS : x ∈ S
    · simp [hS]
    · rw [gradient_supported F t.val (fun ht => hS (t.property ht)),inner_zero_left]
      rfl
  have hv : ⟪v,z⟫_ℝ = 0 := e (localGradients.member _ _ (u := (b,v)) h)
  have h0 : ⟪z,z⟫_ℝ = 0 := by
    refine Eq.trans ?_ hv
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases hS : x ∈ S <;> simp [hx,hS]
  rw [inner_self_eq_zero.mp h0] at hz
  filter_upwards [hz,Lp.coeFn_zero Z 2 μ] with x hx h'
  intro hS
  rw [h',indicator_of_mem (show x ∈ Sᶜ from hS)] at hx
  exact hx.symm

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem multiply_graph {T : Set X} (g : smoothTests (H n) X)
    (hg : tsupport (g.val : X → ℝ) ⊆ S) {b : Lp ℝ 2 μ} {v : Lp Z 2 μ}
    (h : (b,v) ∈ dirichletGraph μ F.grad T) :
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
  rintro _ ⟨t,_,rfl⟩
  refine ⟨testProduct g t,tsupport_mul_subset_left.trans hg,?_⟩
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
private theorem localized_gradient (ho : IsOpen S)
    {b : Lp ℝ 2 μ} {v : Lp Z 2 μ} (h : (b,v) ∈ dirichletGraph μ F.grad S)
    (u : smoothTests (H n) X) (he : ∀ᵐ x ∂μ, x ∈ S → b x = u.val x)
    (g : smoothTests (H n) X) (hg : tsupport (g.val : X → ℝ) ⊆ S) :
    ∀ᵐ x ∂μ, g.val x • (v x - F.grad u x) = 0 := by
  have h' : (testInclusion μ u,F.grad u) ∈ dirichletGraph μ F.grad univ :=
    subset_closure (show (testInclusion μ u,F.grad u) ∈
      (testsIn (H n) (univ : Set X)).map ((testInclusion μ).prod F.grad) from
        ⟨u,subset_univ _,rfl⟩)
  let a := CutoffField.scalar μ ℝ g.val.contMDiff.continuous g.property
  let c := CutoffField.scalar μ Z g.val.contMDiff.continuous g.property
  let d := F.firstField g
  let w := testInclusion μ u
  have he' : ∀ᵐ x ∂μ, x ∈ S → b x = w x := by
    filter_upwards [he,(test_memLp μ u).coeFn_toLp] with x hx hy
    exact fun hS => (hx hS).trans hy.symm
  have h₁ : a.mul b = a.mul w := by
    apply Lp.ext
    filter_upwards [he',a.ae b,a.ae w] with x hx hb hw
    rw [hb,hw]
    by_cases hx' : x ∈ S
    · rw [hx hx']
    · have h0 := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (g.val : X → ℝ)
        from fun ht => hx' (hg ht))
      simp [a,CutoffField.scalar,h0]
  have h₂ : d.mul b = d.mul w := by
    apply Lp.ext
    filter_upwards [he',d.ae b,d.ae w] with x hx hb hw
    rw [hb,hw]
    by_cases hx' : x ∈ S
    · rw [hx hx']
    · change b x • gradientField F.frame g x = w x • gradientField F.frame g x
      rw [gradient_supported F g (fun ht => hx' (hg ht)),smul_zero,smul_zero]
  have hp := (dirichletGraph μ F.grad S).sub_mem
    (multiply_graph F g hg h) (multiply_graph F g hg h')
  change (a.mul b - a.mul w,c.mul v + d.mul b - (c.mul (F.grad u) + d.mul w)) ∈
    dirichletGraph μ F.grad S at hp
  rw [h₁,h₂,sub_self,add_sub_add_right_eq_sub] at hp
  have heq := sub_eq_zero.mp (gradient_zero F ho hp)
  have ha := c.ae v
  rw [heq] at ha
  filter_upwards [ha,c.ae (F.grad u)] with x hx hy
  rw [smul_sub,sub_eq_zero]
  exact hx.symm.trans hy

/-- The weak gradient of a Dirichlet solution agrees on the open
sublevel with the gradient of its smooth representative. -/
theorem gradient_interior (ho : IsOpen S)
    {b : Lp ℝ 2 μ} {v : Lp Z 2 μ} (h : (b,v) ∈ dirichletGraph μ F.grad S)
    (u : smoothTests (H n) X) (he : ∀ᵐ x ∂μ, x ∈ S → b x = u.val x) :
    ∀ᵐ x ∂μ, x ∈ S → v x = gradientField F.frame u x := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have hl := ((Lp.memLp v).locallyIntegrable (by norm_num)).sub
    ((Lp.memLp (F.grad u)).locallyIntegrable (by norm_num))
  have h0 : ∀ᵐ x ∂μ, x ∈ S → (⇑v - ⇑(F.grad u)) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,H n)
      (hl.locallyIntegrableOn S)
    intro g hg hk hs
    exact integral_eq_zero_of_ae (localized_gradient F ho h u he ⟨⟨g,hg⟩,hk⟩ hs)
  filter_upwards [h0,F.grad_ae u] with x hx hu
  intro hS
  exact (sub_eq_zero.mp (hx hS)).trans hu

end DivisorNeighborhoods.Trace.Tensor
