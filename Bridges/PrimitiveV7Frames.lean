module

public import Bridges.PrimitiveV7Order
public import Bridges.PrimitiveV7Exact
public import Bridges.OpenLength
public import Bridges.OpenBundle

/-!
# One corrected metric and one smooth primitive

First work with any order q ≥ 1. The order, the partition used to glue
the metric, and the comparison frames are fixed in both conclusions.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.EqualNormRefinement
open Filter Set Bundle ANNS.HermitianMetric
open scoped Topology Manifold ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open Kahler Exterior ANNS ManifoldExteriorDerivative Connection Gluing Primitive
attribute [local instance] Primitive.realStructure

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) (D : Equations Y L) (H : Reference L)
    {I : Type} {V : I → Set M} {C : Flat.LineCocycle (E := E) V}
    {m q : ℕ} {A : Jet.DivisorData (E := E) Y m}
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj})
    (B : EqualNormRefinement L C) (a : Assembly.Adapted C A q) (R : Partition a)

/-- The rescaling of [D] for precisely this partition. -/
def corrected : Reference L :=
  let P := B.presentation cover D H hA
  H.rescale (fun x => Real.exp (P.correction a R x)) (P.factor_smooth a R)
    (fun _ => Real.exp_pos _)

omit [FiniteDimensional ℂ E] in
theorem corrected_frame {i : Y} {x : M} (hi : x ∈ a.U i) (hs : ∑ k, R.ρ k x = 1) :
    Real.exp (2 * (R.potential i x).re) =
      (B.corrected cover D H hA a R).r (B.index (a.index i)) x * ‖a.f i x‖ ^ 2 := by
  let P := B.presentation cover D H hA
  let j := B.index (a.index i)
  change _ = Real.exp (P.correction a R x) * H.r j x * ‖a.f i x‖ ^ 2
  rw [mul_assoc]
  exact (P.patch a R hi hs).symm

variable {η ξ : Section (E := E) (M := M) 1}

/-- Exactness across all components, before using any curvature estimate. -/
theorem corrected_chart (hq : 0 < q) (h : R.Represents η ξ) (y : M) (hy : y ∈ Y) :
    let c := chartAt E y
    ∀ᶠ z in 𝓝 (c y), coordinate c ((B.corrected cover D H hA a R).curvatureForm cover) z =
      (2 * Real.pi)⁻¹ • extDeriv (coordinate c (η + ξ)) z := by
  intro c
  let t : Y := ⟨y,hy⟩
  let P := B.presentation cover D H hA
  have hz : D.sectionD cover t = 0 := (D.zero_set cover ▸ hy : y ∈ {x | D.sectionD cover x = 0})
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (a.cover hy)
  obtain ⟨h₁,h₂⟩ := h t i hi
  apply Reference.curvature_d_pair cover _ y _ h₁ h₂
  apply Reference.curvature_potential cover _ y (B.sub _ (a.sub i hi))
    ((a.hol i).contMDiffAt ((a.isOpen i).mem_nhds hi)) (a.nz _ _ hi) (R.smooth_potential P hq t hz hi)
  filter_upwards [Coordinates.pull_eventually E y ((a.isOpen i).eventually_mem hi),
    Coordinates.pull_eventually E y (R.one y hy)] with z hzi hsum
  exact B.corrected_frame cover D H hA a R hzi hsum

include H hA B cover in
theorem original_equation (hq : 0 < q) (h : R.Represents η ξ)
    (y : M) (hy : y ∈ Y) (j : J) (hj : y ∈ W j) :
    DivisibleAt (D.w j) q η y := by
  let t : Y := ⟨y,hy⟩
  let c := chartAt E y
  let P := B.presentation cover D H hA
  have hz : D.sectionD cover t = 0 := (D.zero_set cover ▸ hy : y ∈ {x | D.sectionD cover x = 0})
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (a.cover hy)
  obtain ⟨b,hb,he⟩ := R.factor P hq t hz hi
  have hf : DivisibleAt (P.equation a i) q η y :=
    DivisibleAt.of_factor (P.analytic_equation a hi) hb he (h t i hi).1
  let k := B.index (a.index i)
  have hk : y ∈ W k := B.sub _ (a.sub i hi)
  have ho := (L.isOpen k).inter (L.isOpen j)
  have hn : (a.f i ∘ c.symm) (c y) ≠ 0 := by
    rw [Function.comp_apply,c.left_inv (mem_chart_source E y)]
    exact a.nz _ _ hi
  have ha := Coordinates.analytic_pull ((a.hol i).contMDiffAt ((a.isOpen i).mem_nhds hi))
  have hg := Coordinates.analytic_pull ((L.hol k j).contMDiffAt (ho.mem_nhds
    (show y ∈ W k ∩ W j from ⟨hk,hj⟩)))
  apply hf.change (hg.div ha hn)
  filter_upwards [Coordinates.pull_eventually E y (ho.eventually_mem
    (show y ∈ W k ∩ W j from ⟨hk,hj⟩))] with z hz'
  change D.w k (c.symm z) / a.f i (c.symm z) =
    D.w j (c.symm z) * (L.g k j (c.symm z) / a.f i (c.symm z))
  rw [D.equation k j _ hz',mul_comm (L.g k j _),mul_div_assoc]

end DivisorNeighborhoods.EqualNormRefinement
