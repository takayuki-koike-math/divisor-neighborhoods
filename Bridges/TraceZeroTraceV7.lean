module

public import Bridges.TraceZeroGraphV7
public import Bridges.TraceZeroTraceLocalV7
public import Bridges.TraceZeroTraceWindowV7

/-!
# Zero Dirichlet values in Lemma 2.3

Assume the up-to-boundary smooth representative cited in v7. A nonzero
boundary value would produce a locally harmonic indicator by multiplying
the zero extension by a local reciprocal. ANNS interior regularity rules
out a jump across the regular level.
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
    {U : Set X} {P : SteinPotential n U} {rhs : Lp ℝ 2 μ}

/-- The regularity input from the proof of v7 Lemma 2.3, without
a separate hypothesis about the values of the representative. -/
def BoundarySmoothness (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (grad : smoothTests (H n) X →ₗ[ℝ] Lp Z 2 μ) (P : SteinPotential n U) (rhs : Lp ℝ 2 μ) :=
  ∀ l (v : P.space (localTest grad U) l),
    OnSublevel μ P rhs (localTest grad U) l v →
    ∀ b : Lp ℝ 2 μ, (b,v.val.val) ∈ dirichletGraph μ grad (P.sublevel l) →
    ∃ f : X → ℝ, SmoothUpTo n (closure (P.sublevel l)) f ∧
      ∀ᵐ x ∂μ, x ∈ P.sublevel l → b x = f x

variable [μ.IsOpenPosMeasure] (hcharts : ∀ W : TopologicalSpace.Opens X,
    IsCompact (closure (W : Set X)) → LocalEllipticCharts μ W (OnOpen.pure n W) m)

include hcharts in
theorem trace_zero (l : ℕ) {b : Lp ℝ 2 μ} {v : Lp Z 2 μ}
    (h : (b,v) ∈ dirichletGraph μ F.grad (P.sublevel l))
    (u : smoothTests (H n) X) (he : ∀ᵐ x ∂μ, x ∈ P.sublevel l → b x = u.val x)
    (x : X) (hx : x ∈ frontier (P.sublevel l)) : u.val x = 0 := by
  by_contra hne
  obtain ⟨g,W,hW,hk,hg⟩ := reciprocal_test u x hne
  obtain ⟨a,ha,hzero⟩ := harmonic_cut F (P.sublevel_open l) h u g he W hg
  obtain ⟨V,z,hV,hz,heq⟩ :=
    (hcharts W hk ⟨x,hW⟩).some.continuous_harmonic a hzero
  let R := {y | P.levels l < capped P l y}
  have hr : IsOpen R := isOpen_lt continuous_const (capped_continuous P l)
  have hd : Disjoint (P.sublevel l) R := by
    rw [← capped_strict P l]
    exact disjoint_left.mpr fun y hi hj => lt_asymm (show capped P l y < P.levels l from hi) hj
  apply no_jump (μ := μ) hz (P.sublevel_open l) hx.1 hr (exterior_limit P l hx) hd
    (inter_mem hV (W.isOpen.mem_nhds hW))
  filter_upwards [heq,ha] with y hy h'
  exact fun ht => (hy ht.1).symm.trans (h' ht.2)

include hcharts in
theorem BoundarySmoothness.regularity (h : BoundarySmoothness μ F.grad P rhs) :
    BoundaryRegularity μ F.grad P rhs := by
  intro l v hv b hb
  obtain ⟨f,hf,he⟩ := h l v hv b hb
  refine ⟨f,hf,?_,he⟩
  obtain ⟨g,hg,hgf⟩ := hf.glue
  obtain ⟨χ,hχ,hc,_,hone,_⟩ :=
    Primitive.cutoff_inside (E := H n) (P.compactly_contained l).1 isOpen_univ (subset_univ _)
  let u : smoothTests (H n) X :=
    ⟨⟨fun x => g x * χ x,hg.mul hχ⟩,
      HasCompactSupport.mul_left (f := g) (show HasCompactSupport χ from hc)⟩
  have hu : EqOn (u.val : X → ℝ) f (closure (P.sublevel l)) := by
    intro x hx
    change g x * χ x = f x
    rw [(hone x hx).self_of_nhds,mul_one,hgf hx]
  have ha : ∀ᵐ x ∂μ, x ∈ P.sublevel l → b x = u.val x := by
    filter_upwards [he] with x hx
    exact fun h' => (hx h').trans (hu (subset_closure h')).symm
  intro x hx
  exact (hu hx.1).symm.trans (trace_zero F hcharts l hb u ha x hx)

end DivisorNeighborhoods.Trace.Tensor
