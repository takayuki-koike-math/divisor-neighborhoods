module

public import ANNS.ChapterI.BoundaryDomainStokes

/-!
# Vanishing of a nonnegative face integral

Extend the compactly supported chart form by zero, then restrict it to
the face. This supplies integrability before we use positivity.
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

variable {n : ℕ}

theorem face_sign (i : Fin (n+1)) (η : Model n → Form n)
    {U K : Set (Model n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hη : ContDiffOn ℝ ∞ η U) (hs : ∀ x ∈ U, x ∉ K → η x = 0)
    (hp : ∀ y ∈ U, y i = 0 → 0 ≤ (-faceCoefficient n i (η y)).re) :
    let b := (DomainChartKind.boundary i).boundaryIntegral U η
    0 ≤ b.re ∧ (b.re = 0 → ∀ y ∈ U, y i = 0 → (-faceCoefficient n i (η y)).re = 0) := by
  let g := U.indicator η
  let h : (Fin n → ℝ) → Model n := fun y => i.insertNth 0 y
  let F := fun z => -faceCoefficient n i (g (h z))
  have hh : Continuous h := (faceMap_smooth n i 0).continuous
  have hg : Continuous g := (LocalCalculus.contDiff_indicator hU hK.isClosed hKU hη hs).continuous
  have hc : Continuous F := ((faceCoefficient n i).continuous.comp (hg.comp hh)).neg
  have hk : HasCompactSupport F := by
    let r : Model n → (Fin n → ℝ) := fun y => i.removeNth y
    have hr : Continuous r := continuous_pi fun j => continuous_apply (i.succAbove j)
    apply HasCompactSupport.of_support_subset_isCompact (hK.image hr)
    intro z hz
    have hn : g (h z) ≠ 0 := fun he => hz (by simp [F,he])
    exact ⟨h z,LocalCalculus.indicator_tsupport_subset hK.isClosed hs (subset_tsupport g hn),
      Fin.removeNth_insertNth _ _ _⟩
  have hi : Integrable F := hc.integrable_of_hasCompactSupport hk
  have hpos : 0 ≤ fun z => (F z).re := by
    intro z
    change 0 ≤ (F z).re
    by_cases hy : h z ∈ U
    · rw [show F z = -faceCoefficient n i (η (h z)) by simp [F,g,hy]]
      exact hp _ hy (Fin.insertNth_apply_same _ _ _)
    · simp [F,g,hy]
  have he : ((DomainChartKind.boundary i).boundaryIntegral U η).re = ∫ z, (F z).re := by
    have hm : MeasurableSet (h ⁻¹' U) := hU.measurableSet.preimage hh.measurable
    have heq : F = -(h ⁻¹' U).indicator (fun z => faceCoefficient n i (η (h z))) := by
      funext z
      by_cases hy : h z ∈ U <;> simp [F,g,hy]
    have hd : (∫ z, (F z).re) = (∫ z, F z).re := integral_re hi
    rw [hd,heq]
    simp only [Pi.neg_apply,integral_neg,integral_indicator hm]
    rfl
  constructor
  · rw [he]; exact integral_nonneg hpos
  intro hz y hy hyi
  rw [he] at hz
  have hzero := (integral_eq_zero_iff_of_nonneg hpos hi.re).mp hz
  have hzero' := congrFun (Measure.eq_of_ae_eq hzero (Complex.continuous_re.comp hc) continuous_const) (i.removeNth y)
  have hxy : h (i.removeNth y) = y := by
    change i.insertNth (0 : ℝ) (i.removeNth y) = y
    exact (congrArg (fun r : ℝ => i.insertNth r (i.removeNth y)) hyi.symm).trans
      (Fin.insertNth_self_removeNth _ _)
  simpa [F,hxy,g,hy] using hzero'

open OrientedAtlasIntegral
variable {X A : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {c : A → OpenPartialHomeomorph X (Model n)}
    [IsManifold 𝓘(ℝ,Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- The ANNS partition interface records the sum, support and smoothness.
Choose nonnegative weights on the same finite family of open chart pieces. -/
theorem nonnegative_partition (C : OrientedCover c) (K : Compacts X) :
    ∃ P : CompactSmoothPartition (E := Model n) (fun i => (c i).source) K,
      ∀ j x, 0 ≤ P.weight j x := by
  let P := compactPartition c C K
  let S := fun j : P.Index => Function.support (P.weight j)
  have ho (j : P.Index) : IsOpen (S j) :=
    isOpen_ne_fun (P.weight j).property.continuous continuous_const
  have hc : (K : Set X) ⊆ ⋃ j, S j := by
    intro x hx
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((P.sum_eq_one x hx).trans_ne one_ne_zero)
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Model n)
    K.isCompact.isClosed S ho hc
  have ht (j : P.Index) : tsupport (ρ j) ⊆ tsupport (P.weight j) :=
    (hρ j).trans (subset_tsupport _)
  exact ⟨⟨P.Index,inferInstance,P.chart,fun j => ρ j,
    fun j => (P.compact j).of_isClosed_subset (isClosed_tsupport _) (ht j),
    fun j => (ht j).trans (P.subordinate j),
    fun x hx => ρ.sum_finsupport' x hx (Finset.subset_univ _)⟩, fun j x => ρ.nonneg j x⟩

end DivisorNeighborhoods.Kahler.Boundary
