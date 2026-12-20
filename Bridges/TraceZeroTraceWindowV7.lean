module

public import Bridges.TraceLaplacianProofV7

/-!
# Zero extensions at a regular boundary point in Lemma 2.3

On a neighborhood of a nonzero value, use a smooth test agreeing with
the reciprocal. At a regular boundary point the resulting indicator
cannot agree almost everywhere with a continuous function.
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

section Reciprocal
variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]

theorem reciprocal_test (u : smoothTests (H n) X) (x : X) (hx : u.val x ≠ 0) :
    ∃ (g : smoothTests (H n) X) (W : TopologicalSpace.Opens X), x ∈ W ∧
      IsCompact (closure (W : Set X)) ∧ ∀ y ∈ W, g.val y * u.val y = 1 := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have ho : IsOpen {y | u.val y ≠ 0} := isOpen_ne_fun u.val.contMDiff.continuous continuous_const
  obtain ⟨χ,hχ,hc,hs,hone,_⟩ :=
    Primitive.cutoff_inside (E := H n) (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  let g := fun y => χ y * (u.val y)⁻¹
  have hreg : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ y).mul ((u.val.contMDiff y).inv₀ (hs hy))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change χ z * (u.val z)⁻¹ = 0
      rw [hz,Pi.zero_apply,zero_mul]
  have hg : HasCompactSupport g :=
    HasCompactSupport.mul_right (f' := fun y => (u.val y)⁻¹) (show HasCompactSupport χ from hc)
  have hh : ∀ᶠ y in 𝓝 x, g y * u.val y = 1 := by
    filter_upwards [hone x rfl,ho.mem_nhds hx] with y hy hy'
    change χ y * (u.val y)⁻¹ * u.val y = 1
    rw [hy,one_mul,inv_mul_cancel₀ hy']
  obtain ⟨W,hw,hW,hxW⟩ := mem_nhds_iff.mp hh
  obtain ⟨K,hK,hxK,hi⟩ := exists_compact_between (isCompact_singleton (x := x)) hW
    (singleton_subset_iff.mpr hxW)
  exact ⟨⟨⟨g,hreg⟩,hg⟩,⟨interior K,isOpen_interior⟩,hxK rfl,
    hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK.isClosed),
    fun _ hy => hw (hi (interior_subset hy))⟩

theorem exterior_limit {U : Set X} (P : SteinPotential n U) (l : ℕ)
    {x : X} (hx : x ∈ frontier (P.sublevel l)) :
    x ∈ closure {y | P.levels l < capped P l y} := by
  have ht : capped P l x = P.levels l :=
    frontier_lt_subset_eq (capped_continuous P l) (continuous_const (y := P.levels l))
      ((capped_strict P l).symm ▸ hx)
  by_contra h
  have hle : ∀ᶠ y in 𝓝 x, capped P l y ≤ P.levels l := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact le_of_not_gt (fun h' => hy (subset_closure h'))
  have hmax : IsLocalMax (localFn (H n) (capped P l) x) (chartAt (H n) x x) := by
    filter_upwards [Coordinates.pull_eventually (H n) x hle] with z hz
    simp only [localFn, Function.comp_apply, (chartAt (H n) x).left_inv
      (mem_chart_source _ _), ht]
    exact hz
  exact capped_regular P l x ht hmax.fderiv_eq_zero

end Reciprocal

section Values
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure]

private theorem value_at_closure {x : X} {g : X → ℝ} (hg : ContinuousAt g x)
    {c : ℝ} {S V : Set X} (hS : IsOpen S) (hx : x ∈ closure S) (hV : V ∈ 𝓝 x)
    (he : ∀ᵐ y ∂μ, y ∈ V → y ∈ S → g y = c) : g x = c := by
  by_contra hn
  obtain ⟨W,hw,hW,hxW⟩ := mem_nhds_iff.mp (inter_mem hV
    (hg.preimage_mem_nhds (isOpen_ne.mem_nhds hn)))
  have hp := (hW.inter hS).measure_pos μ (mem_closure_iff.mp hx W hW hxW)
  apply hp.ne'
  apply measure_mono_null _ (ae_iff.mp he)
  intro y hy h
  exact (hw hy.1).2 (h (hw hy.1).1 hy.2)

theorem no_jump {x : X} {g : X → ℝ} (hg : ContinuousAt g x)
    {S V R : Set X} (hS : IsOpen S) (hx : x ∈ closure S) (hR : IsOpen R)
    (hy : x ∈ closure R) (hd : Disjoint S R) (hV : V ∈ 𝓝 x)
    (he : ∀ᵐ y ∂μ, y ∈ V → g y = S.indicator (fun _ => (1 : ℝ)) y) : False := by
  have h₁ : g x = 1 := by
    apply value_at_closure (μ := μ) hg hS hx hV
    filter_upwards [he] with y h
    exact fun hy' hyS => (h hy').trans (indicator_of_mem hyS _)
  have h₀ : g x = 0 := by
    apply value_at_closure (μ := μ) hg hR hy hV
    filter_upwards [he] with y h
    exact fun hy' hyR => (h hy').trans (indicator_of_notMem (fun hs => disjoint_left.mp hd hs hyR) _)
  exact one_ne_zero (h₁.symm.trans h₀)

end Values
end DivisorNeighborhoods.Trace.Tensor
