module

public import Bridges.TraceCutSmoothV7
public import Bridges.TraceSublevelHarmonicV7

/-!
# The localized right hand side in Lemma 2.3

A compactly supported smooth test can be chosen to agree with χⱼ f on a
neighborhood of the closed sublevel. The weak cutoff equation and Green's
identity identify its Laplacian with the normalized right hand side.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open Set Filter Kahler MeasureTheory ANNS.ChapterIII ComplexTangent
open ComplexGeometry (Atlas)
open scoped Topology InnerProductSpace Manifold ContDiff NNReal ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [ChartedSpace (H n) X] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    [IsManifold 𝓘(ℂ,H n) ∞ X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame m Z)
    {Ω : TopologicalSpace.Opens X} (s : SteinCover n Ω) (j : s.ι)
    {u : Lp ℝ 2 μ × Lp Z 2 μ} {d : Lp ℝ 2 μ}

open MetricFrame

omit [MeasurableSpace X] [BorelSpace X] in
private theorem cut_to_test {g : X → ℝ} (hg : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g (Ω : Set X))
    {K : Set X} (hk : IsCompact K) (hi : K ⊆ Ω) :
    ∃ t : smoothTests (H n) X, ∀ x ∈ K, t.val x = g x := by
  let := Gluing.real_manifold (H n) X
  obtain ⟨χ,hχ,hc,hs,h1,_⟩ := Primitive.cutoff_inside (E := H n) hk Ω.isOpen hi
  have ht : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (fun y => χ y * g y) := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ y).mul (hg.contMDiffAt (Ω.isOpen.mem_nhds (hs hy)))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz,Pi.zero_apply,zero_mul]
  refine ⟨⟨⟨_,ht⟩,HasCompactSupport.mul_right (f' := g) (show HasCompactSupport χ from hc)⟩,?_⟩
  intro x hx
  change χ x * g x = g x
  rw [(h1 x hx).self_of_nhds,one_mul]

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem laplace_pair_cut (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {S : Set X} (hi : S ⊆ Ω) (t : smoothTests (H n) X)
    (he : ∀ᵐ x ∂μ, x ∈ S → s.cutScalar j μ u.1 x = t.val x)
    (w : smoothTests (H n) X) (hw : w ∈ testsIn (H n) S) :
    ⟪(F.operators s j).source d u - laplaceTest m t,testInclusion μ w⟫_ℝ = 0 := by
  let Q := F.operators s j
  have hg := F.green_graph (Ω := ⟨_,Ω.isOpen.inter (s.V j).isOpen⟩)
    (u := Q.cut u) (Q.graph hu.1) w
  have hcut : ⟪Q.source d u,testInclusion μ w⟫_ℝ = ⟪s.cutScalar j μ u.1,laplaceTest m w⟫_ℝ :=
    neg_injective ((Q.weak_cut hu (w := w) (Subset.trans hw hi)).symm.trans hg)
  have hloc : ⟪s.cutScalar j μ u.1,laplaceTest m w⟫_ℝ =
      ⟪testInclusion μ t,laplaceTest m w⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,(test_memLp μ t).coeFn_toLp,laplaceTest_ae (m := m) w] with x hx ht hl
    by_cases hs : x ∈ S
    · exact congrArg (fun y => ⟪y,laplaceTest m w x⟫_ℝ) ((hx hs).trans ht.symm)
    have h0 : laplacian m w x = 0 :=
      lap_constant m (notMem_tsupport_iff_eventuallyEq.mp fun h => hs (hw h))
    rw [hl,h0,inner_zero_right,inner_zero_right]
  have hm (v : smoothTests (H n) X) :
      (testInclusion μ v,F.grad v) ∈ dirichletGraph μ F.grad univ :=
    subset_closure (show _ ∈ (testsIn (H n) (univ : Set X)).map ((testInclusion μ).prod F.grad)
      from ⟨v,subset_univ _,rfl⟩)
  have hgreen (v z : smoothTests (H n) X) :
      ⟪F.grad v,F.grad z⟫_ℝ = -⟪testInclusion μ v,laplaceTest m z⟫_ℝ :=
    F.green_graph (Ω := ⊤) (u := (testInclusion μ v,F.grad v)) (hm v) z
  rw [inner_sub_left,sub_eq_zero,hcut,hloc,← real_inner_comm (laplaceTest m t)]
  apply neg_injective
  rw [← hgreen,← hgreen,real_inner_comm]

/-- With the normalization of Lemma 2.3, the right hand side is the
ordinary Laplacian of a smooth representative on every fixed sublevel. -/
theorem sublevel_laplace_test (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω (OnOpen.pure n Ω) u.1 f)
    (P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X))) (l : ℕ) :
    ∃ t : smoothTests (H n) X, ∀ᵐ x ∂μ, x ∈ P.sublevel l →
      4 * Real.pi * (F.operators s j).rhs d u x = MetricFrame.laplacian m t x := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨g,hg,he⟩ := s.cut_smooth j hf
  have hi : closure (P.sublevel l) ⊆ Ω := fun _ hx => (P.closed_sublevel l hx).1.1
  obtain ⟨t,ht⟩ := cut_to_test hg (P.compactly_contained l).1 hi
  have he' : ∀ᵐ x ∂μ, x ∈ P.sublevel l → s.cutScalar j μ u.1 x = t.val x := by
    filter_upwards [he] with x hx
    exact fun h => (hx h.1.1).trans (ht x (subset_closure h)).symm
  let Q := F.operators s j
  let a := Q.source d u - laplaceTest m t
  have ha : ∀ᵐ x ∂μ, x ∈ P.sublevel l → a x = 0 := by
    apply (P.sublevel_open l).ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,H n)
      (((Lp.memLp a).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro v hv hk hs
    let w : smoothTests (H n) X := ⟨⟨v,hv⟩,hk⟩
    have hpair : ⟪a,testInclusion μ w⟫_ℝ = 0 :=
      laplace_pair_cut F s j hu (subset_closure.trans hi) t he' w hs
    rw [L2.inner_def] at hpair
    refine Eq.trans ?_ hpair
    apply integral_congr_ae
    filter_upwards [(test_memLp μ w).coeFn_toLp] with x hx
    change v x • a x = ⟪a x,(test_memLp μ w).toLp _ x⟫_ℝ
    rw [Real.inner_apply,hx,mul_comm]
    rfl
  refine ⟨t,?_⟩
  filter_upwards [ha,Q.rhs_ae d u,Lp.coeFn_sub (Q.source d u) (laplaceTest m t),
    laplaceTest_ae (m := m) t] with x hx hr hsub hl
  intro hs
  rw [indicator_of_mem hs.1] at hr
  have hz := hx hs
  change (Q.source d u - laplaceTest m t : Lp ℝ 2 μ) x = 0 at hz
  rw [hsub,Pi.sub_apply,hl,sub_eq_zero] at hz
  exact hr.trans hz

end DivisorNeighborhoods.Trace.Tensor
