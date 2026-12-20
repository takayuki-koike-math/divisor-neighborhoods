module

public import Bridges.TraceSublevelWeakV7
public import Bridges.TraceTestLaplaceSmoothV7
public import Bridges.TraceCutTestV7
public import Bridges.TraceSublevelGlueV7

/-!
# Boundary regularity in Lemma 2.3 localized to the frontier

The cut solution is smooth in the interior by Lemma 2.1. The sublevel
solution differs from it by a harmonic function. Thus the only local
extensions needed from boundary regularity are at boundary points.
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
    {P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X))}
    {u : Lp ℝ 2 μ × Lp Z 2 μ} {d : Lp ℝ 2 μ}

/-- The local assertion still needed from boundary regularity, for
the actual sublevel problems only. -/
def FrontierSmoothness (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (grad : smoothTests (H n) X →ₗ[ℝ] Lp Z 2 μ) {U : Set X}
    (P : SteinPotential n U) (rhs : Lp ℝ 2 μ) :=
  ∀ l, (∃ g : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g ∧
    ∀ᵐ x ∂μ, x ∈ P.sublevel l → 4 * Real.pi * rhs x = g x) →
    ∀ w, WeakPoisson (dirichletGraph μ grad (P.sublevel l)) ((4 * Real.pi) • rhs) w →
      ∀ x ∈ frontier (P.sublevel l), LocalRepresentative n μ (P.sublevel l) w.1 x

/-- The actual load on the closed sublevel has a smooth extension.
It is the Laplacian of a compactly supported smooth representative
of the cutoff solution near the closed sublevel. -/
theorem sublevel_load (hn : 1 ≤ n) (hk : k.IsKahler)
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω (OnOpen.pure n Ω) u.1 f)
    (P : SteinPotential n ((Ω : Set X) ∩ (s.V j : Set X))) (l : ℕ) :
    ∃ g : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g ∧
      ∀ᵐ x ∂μ, x ∈ P.sublevel l → 4 * Real.pi * (F.operators s j).rhs d u x = g x := by
  obtain ⟨t,ht⟩ := sublevel_laplace_test F s j hu hf P l
  exact ⟨_,MetricFrame.laplacian_smooth m hn hk t,ht⟩

variable (hcharts : ∀ W : TopologicalSpace.Opens X,
    IsCompact (closure (W : Set X)) → LocalEllipticCharts μ W (OnOpen.pure n W) m)

include hcharts in
theorem interior_sublevel (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω (OnOpen.pure n Ω) u.1 f)
    (l : ℕ) (v : P.space (localTest F.grad ((Ω : Set X) ∩ (s.V j : Set X))) l)
    (hv : OnSublevel μ P ((F.operators s j).rhs d u) (localTest F.grad ((Ω : Set X) ∩ (s.V j : Set X))) l v)
    {b : Lp ℝ 2 μ} (hb : (b,v.val.val) ∈ dirichletGraph μ F.grad (P.sublevel l))
    (x : X) (hx : x ∈ P.sublevel l) : LocalRepresentative n μ (P.sublevel l) b x := by
  let W : TopologicalSpace.Opens X := ⟨P.sublevel l,P.sublevel_open l⟩
  let a := ((F.operators s j).cut u).1
  obtain ⟨V,g,ho,hxV,hg,he⟩ := (hcharts W (P.compactly_contained l).1 ⟨x,hx⟩).some.smooth_harmonic
    (b - a) (sublevel_harmonic F s j hu l v hv hb)
  obtain ⟨w,hw,he'⟩ := s.cut_smooth j hf
  have hi : P.sublevel l ⊆ (Ω : Set X) := fun _ h => h.1.1
  refine ⟨V ∩ P.sublevel l,g + w,ho.inter (P.sublevel_open l),⟨hxV,hx⟩,
    (hg.mono inter_subset_left).add (hw.mono (inter_subset_right.trans hi)),?_⟩
  filter_upwards [he,he',Lp.coeFn_sub b a] with y hy hy' hs
  intro h
  have ha : a y = w y := hy' (hi h.2)
  have hh : (b - a) y = g y := hy h.1.1
  rw [hs,Pi.sub_apply,ha] at hh
  exact sub_eq_iff_eq_add.mp hh

variable [μ.IsOpenPosMeasure]

include hcharts in
theorem FrontierSmoothness.smooth (hn : 1 ≤ n) (hk : k.IsKahler)
    (hu : WeakPoisson (dirichletGraph μ F.grad Ω) d u)
    {f : Ω → ℝ} (hf : SmoothRepresentative μ Ω (OnOpen.pure n Ω) u.1 f)
    (h : FrontierSmoothness μ F.grad P ((F.operators s j).rhs d u)) :
    BoundarySmoothness μ F.grad P ((F.operators s j).rhs d u) := by
  intro l v hv b hb
  apply glue_local (P.sublevel_open l) (P.compactly_contained l).1
  intro x hx
  by_cases hx' : x ∈ P.sublevel l
  · exact interior_sublevel F s j hcharts hu hf l v hv hb x hx'
  exact h l (sublevel_load F s j hn hk hu hf P l) _ (sublevel_weak hv hb) x
    ⟨hx,fun h => hx' (interior_subset h)⟩

end DivisorNeighborhoods.Trace.Tensor
