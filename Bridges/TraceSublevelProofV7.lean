module

public import Bridges.TraceBoundaryIntegralV7

/-!
# From boundary regularity to the finite problems of Lemma 2.3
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
    {U : Set X} {P : SteinPotential n U} {rhs : Lp ℝ 2 μ}

/-- Local smooth extension up to the boundary for the actual scalar
solution, with zero Dirichlet values. No formula for its derivatives or
its volume or surface integrals is assumed. -/
def BoundaryRegularity (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (grad : smoothTests (H n) X →ₗ[ℝ] Lp Z 2 μ) (P : SteinPotential n U) (rhs : Lp ℝ 2 μ) :=
  ∀ l (v : P.space (localTest grad U) l),
    OnSublevel μ P rhs (localTest grad U) l v →
    ∀ b : Lp ℝ 2 μ, (b,v.val.val) ∈ dirichletGraph μ grad (P.sublevel l) →
    ∃ f : X → ℝ, SmoothUpTo n (closure (P.sublevel l)) f ∧
      (∀ x ∈ frontier (P.sublevel l), f x = 0) ∧
      ∀ᵐ x ∂μ, x ∈ P.sublevel l → b x = f x

omit [MeasurableSpace X] [BorelSpace X] in
private theorem extend_solution {S : Set X} (hk : IsCompact (closure S)) {f : X → ℝ}
    (hf : SmoothUpTo n (closure S) f) :
    ∃ u : smoothTests (H n) X, EqOn (u.val : X → ℝ) f (closure S) := by
  obtain ⟨g,hg,he⟩ := hf.glue
  obtain ⟨χ,hχ,hc,_,hone,_⟩ :=
    Primitive.cutoff_inside (E := H n) hk isOpen_univ (subset_univ _)
  refine ⟨⟨⟨fun x => g x * χ x,hg.mul hχ⟩,
    HasCompactSupport.mul_left (f := g) (show HasCompactSupport χ from hc)⟩,?_⟩
  intro x hx
  change g x * χ x = f x
  rw [(hone x hx).self_of_nhds,mul_one,he hx]

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X] [CompleteSpace Z] in
private theorem graph_mono {S : Set X} (hi : S ⊆ U)
    {grad : smoothTests (H n) X →ₗ[ℝ] Lp Z 2 μ} :
    dirichletGraph μ grad S ≤ dirichletGraph μ grad U := by
  intro x hx
  refine closure_mono ?_ hx
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t,fun _ hy => hi (ht hy),rfl⟩

variable {J : localGradients F.grad U →L[ℝ] Lp ℝ 2 μ}
    (hJ : ∀ t, J (localTest F.grad U t) = testInclusion μ t.val)

include hJ in
theorem BoundaryRegularity.test (q : BoundaryRegularity μ F.grad P rhs)
    (l : ℕ) (v : P.space (localTest F.grad U) l)
    (hv : OnSublevel μ P rhs (localTest F.grad U) l v) :
    ∃ u : smoothTests (H n) X,
      (∀ x ∈ frontier (P.sublevel l), u.val x = 0) ∧
      ∀ b : Lp ℝ 2 μ, (b,v.val.val) ∈ dirichletGraph μ F.grad (P.sublevel l) →
        ∀ᵐ x ∂μ, x ∈ P.sublevel l → b x = u.val x := by
  obtain ⟨f,hf,h0,he⟩ := q l v hv _ (sublevel_graph hJ v)
  obtain ⟨u,hu⟩ := extend_solution (P.compactly_contained l).1 hf
  refine ⟨u,fun x hx => (hu hx.1).trans (h0 x hx),?_⟩
  intro b hb
  have e : J v.val = b := function_of_gradient (v := v.val) hJ
    ((graph_mono (U := U) (S := P.sublevel l) inter_subset_left) hb)
  rw [← e]
  filter_upwards [he] with x hx
  exact fun h => (hx h).trans (hu (subset_closure h)).symm

variable [FiniteDimensional ℝ Z]
    {Ω : TopologicalSpace.Opens X} [ChartedSpace (H n) Ω]
    [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}
    (s : SteinCover n Ω) (hF : ∀ x, Function.Bijective (F.frame x))
    (hm : ∀ j, AEStronglyMeasurable (F.errorOp s hF j) μ)
    (hb : ∀ j, ∃ L, ∀ x, ‖F.errorOp s hF j x‖ ≤ L)

theorem boundary_problems (hn : 2 ≤ n) (hω : Restriction k κ)
    (j : s.ι) {P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X))}
    {J : localGradients F.grad ((Ω : Set X) ∩ (s.V j : Set X)) →L[ℝ] Lp ℝ 2 μ}
    (hJ : ∀ t, J (localTest F.grad _ t) = testInclusion μ t.val)
    (hG : ∀ l, Nonempty (BoundaryIntegration m P l))
    (q : BoundaryRegularity μ F.grad P rhs) :
    Nonempty (BoundaryProblems μ κ s.weights j ((Ω : Set X) ∩ (s.V j : Set X)) F.grad
      ((F.errors s hF hm hb).form F.grad j) P rhs) := by
  choose u h0 he using BoundaryRegularity.test F hJ q
  refine ⟨⟨fun l v hv => (u l v hv).val ∘ Subtype.val,?_,?_,?_⟩⟩
  · intro l v hv b h
    filter_upwards [(ae_restrict_iff_subtype Ω.isOpen.measurableSet).mp
      (ae_restrict_of_ae (he l v hv b h))] with y hy
    exact hy
  · intro l v hv x _
    exact ⟨univ,_,isOpen_univ,mem_univ x,
      (hω.restrict_levi (u l v hv).val.contMDiff).1.contMDiffOn,fun _ _ => rfl⟩
  · intro l v hv
    obtain ⟨G⟩ := hG l
    have h := sublevel_graph hJ v
    have e := error_integral F s hF hm hb j (P.sublevel_open l) (P.compactly_contained l).1
      (fun _ hx => hx.1.1) (v := v.val) h (u l v hv) (he l v hv _ h)
    exact G.sublevel (u l v hv) (s.weights.smooth j) hn hω inter_subset_left
      (h0 l v hv) (s.weights.nonneg j) e

end DivisorNeighborhoods.Trace.Tensor
