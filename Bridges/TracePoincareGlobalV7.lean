module

public import Bridges.TraceLaplacianProofV7

/-!
# The Poincaré estimate on the auxiliary domains of Lemma 2.1

A common compact support with nonempty exterior gives a region where
the zero extensions are controlled. Propagate the estimate across
overlapping neighborhoods by bounding the local additive constants.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Poincare

open Set MeasureTheory Filter
open scoped Topology ENNReal

section Local

variable {X T : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (u : T → X → ℝ) (E : T → ℝ)

private def Controlled (V : Set X) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ i, (∫ x in V, u i x ^ 2 ∂μ) ≤ D * E i

variable (hc : ∀ i, Continuous (u i)) (hi : ∀ i, Integrable (fun x => u i x ^ 2) μ)

include hc hi in
/-- The overlap controls the constant in a local Poincaré estimate. -/
private theorem propagate [μ.IsOpenPosMeasure] {U V : Set X}
    (ho : IsOpen U) (hf : μ U < ⊤) (hv : IsOpen V) (hne : (U ∩ V).Nonempty)
    (hV : Controlled μ u E V) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ i, ∃ a : ℝ, (∫ y in U, (u i y - a)^2 ∂μ) ≤ C * E i) :
    Controlled μ u E U := by
  obtain ⟨D,hD,hd⟩ := hV
  have hw : μ (U ∩ V) < ⊤ := (measure_mono inter_subset_left).trans_lt hf
  have hp : 0 < μ.real (U ∩ V) :=
    ENNReal.toReal_pos ((ho.inter hv).measure_pos μ hne).ne' hw.ne
  let A := (2 * D + 2 * C) / μ.real (U ∩ V)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨2 * C + 2 * μ.real U * A, by positivity, fun i => ?_⟩
  obtain ⟨a,h⟩ := hU i
  have hsq : IntegrableOn (fun x => (u i x - a)^2) U μ := by
    have h₁ := ((hi i).integrableOn (s := U)).const_mul (2 : ℝ)
    have h₂ := integrableOn_const (C := 2 * a^2) hf.ne
    apply (h₁.add h₂).mono_nonneg (((hc i).sub continuous_const).pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun x => sq_nonneg _
    · refine Eventually.of_forall fun x => ?_
      change (u i x - a)^2 ≤ 2 * (u i x)^2 + 2 * a^2
      nlinarith [sq_nonneg (u i x + a)]
  have hδ := hsq.mono_set (s := U ∩ V) inter_subset_left
  have he : a^2 ≤ A * E i := by
    rw [show A * E i = ((2 * D + 2 * C) * E i) / μ.real (U ∩ V) by unfold A; ring,
      le_div_iff₀ hp,mul_comm]
    calc μ.real (U ∩ V) * a ^ 2
      _ = ∫ _ in U ∩ V, a ^ 2 ∂μ := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ x in U ∩ V, 2 * u i x ^ 2 + 2 * (u i x - a) ^ 2 ∂μ := by
        refine integral_mono (integrableOn_const hw.ne)
          (((hi i).integrableOn.const_mul _).add (hδ.const_mul _)) ?_
        intro x
        dsimp
        nlinarith [sq_nonneg (2 * u i x - a)]
      _ = 2 * (∫ x in U ∩ V, u i x ^ 2 ∂μ) + 2 * (∫ x in U ∩ V, (u i x - a)^2 ∂μ) := by
        rw [integral_add ((hi i).integrableOn.const_mul _) (hδ.const_mul _),
          integral_const_mul,integral_const_mul]
      _ ≤ 2 * (D * E i) + 2 * (C * E i) := by
        gcongr
        · exact (setIntegral_mono_set (s := U ∩ V) (t := V) (hi i).integrableOn
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun _ h' => h'.2)).trans (hd i)
        · exact (setIntegral_mono_set (s := U ∩ V) hsq (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun _ h' => h'.1)).trans h
      _ = (2 * D + 2 * C) * E i := by ring
  calc (∫ x in U, u i x ^ 2 ∂μ)
    _ ≤ ∫ x in U, 2 * (u i x - a) ^ 2 + 2 * a^2 ∂μ := by
      refine integral_mono (hi i).integrableOn
        ((hsq.const_mul _).add (integrableOn_const hf.ne)) ?_
      intro x
      dsimp
      nlinarith [sq_nonneg (u i x - 2 * a)]
    _ = 2 * (∫ x in U, (u i x - a)^2 ∂μ) + μ.real U * (2 * a^2) := by
      rw [integral_add (hsq.const_mul _) (integrableOn_const hf.ne),
        integral_const_mul,setIntegral_const,smul_eq_mul]
    _ ≤ 2 * (C * E i) + μ.real U * (2 * (A * E i)) := by gcongr
    _ = (2 * C + 2 * μ.real U * A) * E i := by ring

include hi in
omit [TopologicalSpace X] [BorelSpace X] in
private theorem combine {U V : Set X} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hU : Controlled μ u E U) (hV : Controlled μ u E V) :
    Controlled μ u E (U ∪ V) := by
  obtain ⟨A,hA,ha⟩ := hU
  obtain ⟨B,hB,hb⟩ := hV
  refine ⟨A + B, add_nonneg hA hB, fun i => ?_⟩
  rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hv.diff hu)
    (hi i).integrableOn (hi i).integrableOn, add_mul]
  exact add_le_add (ha i) ((setIntegral_mono_set (s := V \ U) (t := V)
    (hi i).integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => h.1)).trans (hb i))

end Local

/-- Local bounds modulo an additive constant give a single bound for
functions with support in a fixed compact set with nonempty exterior. -/
theorem global_bound {X T : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (u : T → X → ℝ) (E : T → ℝ) (he : ∀ i, 0 ≤ E i)
    (hc : ∀ i, Continuous (u i)) (hi : ∀ i, Integrable (fun x => u i x ^ 2) μ)
    (K : Set X) (hk : IsCompact K) (hn : Kᶜ.Nonempty)
    (hz : ∀ i x, x ∉ K → u i x = 0)
    (hl : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ U < ⊤ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ a : ℝ, (∫ y in U, (u i y - a)^2 ∂μ) ≤ C * E i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (∫ x, u i x ^ 2 ∂μ) ≤ C * E i := by
  let S := {x : X | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Controlled μ u E V}
  have hne : S.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,Kᶜ,hk.isClosed.isOpen_compl,hx,1,zero_le_one,fun i => ?_⟩
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun y hy => by rw [hz i y hy]; norm_num),one_mul]
    exact he i
  have hop : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨V,hV,hx,h⟩
    exact ⟨V,fun y hy => ⟨V,hV,hy,h⟩,hV,hx⟩
  have hcl : IsClosed S := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨U,ho,hxU,hf,C,hC,hU⟩ := hl x
    obtain ⟨y,hy,V,hv,hyV,hV⟩ := mem_closure_iff.mp hx U ho hxU
    exact ⟨U,ho,hxU,propagate μ u E hc hi ho hf hv ⟨y,hy,hyV⟩ hV hC hU⟩
  have hall : S = univ := (show IsClopen S from ⟨hcl,hop⟩).eq_univ hne
  have hK : ∃ V : Set X, K ⊆ V ∧ IsOpen V ∧ Controlled μ u E V := by
    apply hk.induction_on (p := fun A => ∃ V : Set X, A ⊆ V ∧ IsOpen V ∧ Controlled μ u E V)
    · exact ⟨∅,Subset.rfl,isOpen_empty,0,le_rfl,fun i => by simp⟩
    · rintro _ _ h ⟨V,hV,hv,hcV⟩
      exact ⟨V,h.trans hV,hv,hcV⟩
    · rintro _ _ ⟨U,hU,hu,hcU⟩ ⟨V,hV,hv,hcV⟩
      exact ⟨U ∪ V,union_subset_union hU hV,hu.union hv,
        combine μ u E hi hu.measurableSet hv.measurableSet hcU hcV⟩
    · intro x _
      obtain ⟨V,hv,hx,hV⟩ := show x ∈ S by rw [hall]; exact mem_univ x
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hx),V,Subset.rfl,hv,hV⟩
  obtain ⟨V,hV,_,C,hC,h⟩ := hK
  refine ⟨C,hC,fun i => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    (f := fun x => u i x ^ 2) (μ := μ) (fun x hx => by
      rw [hz i x (mt (@hV x) hx)]; norm_num)]
  exact h i

end DivisorNeighborhoods.Trace.Poincare
