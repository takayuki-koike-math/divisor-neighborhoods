module

public import Bridges.Dirichlet.WeightsInput

/-!
# The test on V and the error integral on Ω ∩ V in Lemma 2.3
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Set Filter Kahler MeasureTheory
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {V Ω : TopologicalSpace.Opens X}

namespace LocalTest

/-- Zero extension of the test to X. -/
def extend (φ : V → ℝ) (x : X) : ℝ := if h : x ∈ V then φ ⟨x,h⟩ else 0

theorem extend_val (φ : V → ℝ) (y : V) : extend φ y.val = φ y := dite_eq_left y.property

/-- The zero extension satisfies the ambient test hypotheses. -/
theorem extension [T2Space X] {φ : V → ℝ} (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ)
    (hk : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) :
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (extend φ) ∧ HasCompactSupport (extend φ) ∧
      (∀ x, 0 ≤ extend φ x) ∧ tsupport (extend φ) ⊆ (V : Set X) := by
  have hc : IsCompact ((Subtype.val : V → X) '' tsupport φ) := hk.image continuous_subtypeVal
  have h : tsupport (extend φ) ⊆ (Subtype.val : V → X) '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_cases hxV : x ∈ V
    · exact ⟨⟨x,hxV⟩,subset_tsupport φ (by simpa [extend,hxV] using
        (show extend φ x ≠ 0 from hx)),rfl⟩
    · exact False.elim (hx (by simp [extend,hxV]))
  have hV : tsupport (extend φ) ⊆ (V : Set X) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := h hx
    exact y.property
  refine ⟨?_,hc.of_isClosed_subset (isClosed_tsupport _) h,?_,hV⟩
  · intro x
    by_cases hx : x ∈ V
    · apply (contMDiffAt_subtype_iff (x := (⟨x,hx⟩ : V)) (f := extend φ)).mp
      exact (hf ⟨x,hx⟩).congr_of_eventuallyEq (Eventually.of_forall (extend_val φ))
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hV x) hx))
  · intro x
    by_cases hx : x ∈ V
    · exact (extend_val φ ⟨x,hx⟩).symm ▸ hn ⟨x,hx⟩
    · simp [extend,hx]

end LocalTest

namespace ErrorPairing
variable [MeasurableSpace X] {μ : Measure X}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {t : SteinCover n Ω} (A : ErrorPairing t μ Z) {φ : X → ℝ}

theorem test_off (hs : tsupport φ ⊆ (V : Set X)) (z : Lp Z 2 μ)
    {x : X} (hx : x ∉ (Ω : Set X) ∩ (V : Set X)) : A.test φ z x = 0 := by
  by_cases ho : x ∈ Ω
  · have hz : levi (H n) φ x = 0 :=
      levi_of_zero (notMem_tsupport_iff_eventuallyEq.mp fun h => hx ⟨ho,hs h⟩)
    simp [test,ho,hz]
  · simp [test,ho]

theorem test_integral (hs : tsupport φ ⊆ (V : Set X)) (z : Lp Z 2 μ) :
    ∫ x in (Ω : Set X) ∩ (V : Set X), A.test φ z x ∂μ = ∫ x, A.test φ z x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => A.test_off hs z

end ErrorPairing
end DivisorNeighborhoods.Trace
