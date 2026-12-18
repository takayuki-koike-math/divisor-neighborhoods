module

public import Bridges.DNFSForm

/-!
# Compactness for the regular-level argument

Use one fixed truncation from v7. The lower cut has vanishing Levi form
near the outer end. The upper cut uses divergence at the divisor.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Exterior Bundle
variable {E X M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace X]
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M} {Φ : M → ℝ} {c t : ℝ}
    {F : Type} {V : M → Type} [∀ y, NormedAddCommGroup (V y)]
    {σ : ∀ y, V y} {K : Set M}

theorem bounded_slice [T2Space M] (r : Region σ p K)
    (hcont : ContinuousOn Φ (K \ {y | σ y = 0})) (ho : OuterBound σ p K Φ c)
    (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop) (B : ℝ) :
    ∃ S : Compacts X, ∀ x, c ≤ Φ (p x) → Φ (p x) ≤ B → x ∈ S := by
  have ht' := ht.eventually (eventually_gt_atTop B)
  obtain ⟨T,hT,hsub⟩ := Filter.mem_comap.mp ht'
  obtain ⟨U,hU,hY,hUT⟩ := mem_nhdsSet_iff_exists.mp hT
  let L := K \ U
  have hl : IsCompact L := r.closure_compact.diff hU
  have hL : L ⊆ K \ {y | σ y = 0} := sdiff_subset_sdiff_right hY
  let A := L ∩ Φ ⁻¹' Ici c
  have ha : IsCompact A := hl.of_isClosed_subset
    ((hcont.mono hL).preimage_isClosed_of_isClosed hl.isClosed isClosed_Ici) inter_subset_left
  have har : A ⊆ range p := fun y hy => ho y hy.1.1 (hL hy.1).2 hy.2
  have hca := r.embedding.isCompact_iff.mpr (show IsCompact (p '' (p ⁻¹' A)) by
    rw [image_preimage_eq_of_subset har]; exact ha)
  refine ⟨⟨p ⁻¹' A,hca⟩,fun x hx hb => ⟨⟨r.inside x,?_⟩,hx⟩⟩
  exact fun hu => hb.not_gt (hsub (show x ∈ p ⁻¹' T from hUT hu))

theorem test_support [T2Space M] (r : Region σ p K) (k : Background E M)
    (hu : Regular E p Φ) (hcont : ContinuousOn Φ (K \ {y | σ y = 0}))
    (ho : OuterBound σ p K Φ c) (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (m : ℕ) (ht' : 0 < t) :
    ∃ S : Compacts X, (∀ x ∉ S, test k p (Cutoff.truncate c ∘ Φ) m t x = 0) ∧
      (∀ x, Cutoff.truncate c (Φ (p x)) = t → x ∈ S) := by
  let : Ring (Total E) := inferInstance
  obtain ⟨S,hS⟩ := bounded_slice r hcont ho ht (max (c+1) (t+2+Cutoff.offset c))
  have hs (x : X) (h₁ : c ≤ Φ (p x)) (h₂ : Cutoff.truncate c (Φ (p x)) ≤ t+2) : x ∈ S := by
    apply hS _ h₁
    rcases le_total (Φ (p x)) (c+1) with h|h
    · exact le_max_of_le_left h
    · rw [Cutoff.truncate_affine h] at h₂
      exact le_max_of_le_right (by linarith)
  refine ⟨S,?_,?_⟩
  · intro x hx
    by_cases hc : c ≤ Φ (p x)
    · have hh : t+2 ≤ Cutoff.truncate c (Φ (p x)) := (lt_of_not_ge (fun hl => hx (hs x hc hl))).le
      rw [test,Pi.mul_apply,value,Function.comp_apply,Function.comp_apply,
        cap_zero hh,Complex.ofReal_zero,put_scalar,map_zero,zero_mul]
    · rw [test,Pi.mul_apply,primitive,Pi.mul_apply,Pi.mul_apply,hessian,
        (hu x).truncate_off (lt_of_not_ge hc),map_zero,zero_mul,mul_zero,mul_zero]
  · intro x he
    apply hs x _ (by linarith)
    by_contra! hh
    rw [Cutoff.truncate_zero hh.le] at he
    exact ht'.ne he

end DivisorNeighborhoods.Kahler.Boundary
