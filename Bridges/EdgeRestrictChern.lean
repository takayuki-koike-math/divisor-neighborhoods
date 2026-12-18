module

public import Bridges.EdgeOverMass

/-!
# Restricting the metric of Lemma 4.1 to the neighborhood of Lemma 4.2
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Ueda Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

open Bundle
open ANNS.HermitianMetric ANNS.ChapterII.Ringed
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D) (h : A.Pure n) (O : Opens X)



open Exterior Coefficients

theorem restrict_chern (m : (line A D).data.Metric) (x : O) :
    chernAt (Atlas.open_pure h O) (F.restrictMetric h O m) x = chernAt h m x.val := by
  let := h.charted
  let := h.complex ∞
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  have hc := chernAt_type g (F.restrictMetric h O m) x
  have hc' := chernAt_type h m x.val
  have hh := ofType_iff.mpr (Submodule.sub_mem _ (ofType_iff.mp hc) (ofType_iff.mp hc'))
  apply sub_eq_zero.mp
  apply (realize11_zero_iff hh).mp
  apply put_injective
  rw [← realize_type11 hh,map_sub,realize_type11 hc,realize_type11 hc',map_zero]
  apply sub_eq_zero.mpr
  obtain ⟨i,hi⟩ := F.localCover h O x
  rw [(F.lineCharts h).read_reference m]
  unfold restrictMetric
  rw [LineCharts.read_center,Reference.curvature_frame _ _ hi,
    Reference.curvature_frame (i := i) _ _ hi.1]
  exact congrArg put (Native.open_jet h (((F.lineCharts h).reference m).frameWeight i) x).2.2

theorem small_restrict (a : Fundamental.Metric (Atlas.open_pure h O)) {μ : ℕ}
    (m₀ m : (line A D).data.Metric) :
    smallOver h F.effective a (F.restrictMetric h O m₀) (F.restrictMetric h O m) μ ↔
      smallOn h F.effective a m₀ m μ := by
  unfold smallOver smallOn chernBound
  rw [F.radius_restrict h O m₀]
  simp only [F.restrict_chern h O m,Function.comp_apply]

include h in
theorem over_comparison (hd : Weil.Effective D)
    (m₀ m₁ : (lineOver A D O).data.Metric)
    (hY : IsCompact (supportOf A D)) (hO : supportOf A D ⊆ O) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝ˢ (Shrink.inside O (supportOf A D)),
      radiusOver O hd m₀ x ≤ C * radiusOver O hd m₁ x := by
  let := (Atlas.open_pure h O).charted
  let := Native.group (lineOver A D O).data
  let := Native.normed (lineOver A D O).data
  obtain ⟨b,hb⟩ := Native.bundle (lineOver A D O).data
  have : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace (H n) O
  obtain ⟨K,hK,hi,_⟩ := exists_compact_between (Shrink.compact hO hY) isOpen_univ (subset_univ _)
  obtain ⟨C,_,hC,_,h⟩ := (overMetric O m₀).metricNorm_compact_equivalent (overMetric O m₁) hK
  refine ⟨C,hC,?_⟩
  filter_upwards [mem_nhdsSet_iff_forall.mpr
    (show ∀ x ∈ Shrink.inside O (supportOf A D), K ∈ 𝓝 x from
      fun _ hx => mem_interior_iff_mem_nhds.mp (hi hx))] with x hx
  exact (h x hx (sectionOver hd O x)).1

theorem change_reference (hd : Weil.Effective D)
    (a : Fundamental.Metric (Atlas.open_pure h O)) {μ : ℕ}
    (m₀ m₁ m : (lineOver A D O).data.Metric)
    (hY : IsCompact (supportOf A D)) (hO : supportOf A D ⊆ O)
    (hs : smallOver h hd a m₀ m μ) : smallOver h hd a m₁ m μ := by
  obtain ⟨B,hB,hb⟩ := hs
  obtain ⟨C,hC,hc⟩ := over_comparison h O hd m₀ m₁ hY hO
  refine ⟨B * C ^ (2 * μ),by positivity,?_⟩
  filter_upwards [hb,hc] with x hx hx'
  intro v
  have he : 0 ≤ OneOne.g (a.val x) v v := by
    by_cases hv : v = 0
    · subst v
      rw [← fundamental_length (a := fun _ : H n => a.val x) (z := 0) (a.property.1 x).isHermitian]
      have hne := line_real_smul (NormalCoordinates.form (fun _ : H n => a.val x) 0) 0 (0 : H n)
      simpa using le_of_eq hne.symm
    exact (OneOne.g_pos (a.property.1 x) v hv).le
  refine (hx v).trans (mul_le_mul_of_nonneg_right ?_ he)
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx' _) hB.le

end WeilFrames
end DivisorNeighborhoods.Lecture
