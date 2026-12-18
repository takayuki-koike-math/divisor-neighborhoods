module

public import Bridges.LectureModelMatrices
public import Bridges.LectureLimit

/-!
# The three integrations from the Kähler form alone

Use the open punctured manifold of §4. The auxiliary function is only
required to be smooth there, continuous up to the outer boundary and
divergent along the inner one. For a log weight these assumptions follow
from the smooth metric and the zero set of its section. The potential
vanishes near the outer boundary. No positivity or growth bound on it is
needed for the signed equalities.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory Set Filter ComplexGeometry Gluing
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {x : X} {u f : X → ℝ} {χ : ℝ → ℝ}

theorem metric_covariant (x : X) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      covariant (Ω.toBackground.coeff x x) = a.val x := by
  let := h.charted
  let := h.complex ∞
  intro Ω he
  change covariant (ANNS.ManifoldExteriorDerivative.coordinate (h.coord x) Ω.sectionForm
    (h.coord x x)) = a.val x
  rw [he, coordinate_section a (h.admitted x) ((h.coord x).map_source (h.mem x)),
    covariant_form, h.matrix_self]

theorem bulk_square (hn : 2 ≤ n) (u : X → ℝ) (x : X) :
    letI := h.charted
    mixedDensity (a.val x) (hessianMatrix n u x) (hessianMatrix n u x) = squareRatio a u x := by
  let := h.charted
  have he := levi_square_density hn (a.property.1 x)
    (localFn (H n) u x) (chartAt (H n) x x)
  change _ = (density n (complexLevi _ _ ^ 2 * ppForm singleRow (a.val x) ^ (n-2)) /
    (a.val x).det).re
  rw [he, mixedDensity, traceProduct, leviSquare, sq, sq, hessianMatrix, complexHessian,
    Matrix.mul_smul, leviEnd]

variable {Y U : Set X}

theorem integration_support (hY : IsClosed Y) (hU : IsOpen U)
    (hsub : Y ⊆ U) (hK : IsCompact (closure U)) (hz : OuterZero u U Y)
    (hc : ContinuousOn f (closure U \ Y)) (ht : Tendsto f (punctured Y) atTop) :
    letI := h.charted
    let p := (Subtype.val : ↥(U \ Y) → X)
    ∀ᶠ s in atTop, ∃ S : Set ↥(U \ Y), IsCompact S ∧
      (∀ x, x ∉ S → (f ∘ p) x ≤ s + 1 → levi (H n) u (p x) = 0) ∧
      Mass.band (f ∘ p) s ⊆ S := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  intro p
  obtain ⟨T,hT,hTU,hT'⟩ := hz.compact (E := H n) hY hU hK
  have hy := hK.of_isClosed_subset hY (hsub.trans subset_closure)
  obtain ⟨L,hL,hYL,hLU⟩ := exists_compact_between hy hU hsub
  obtain ⟨B,hB⟩ := ((hK.diff isOpen_interior).image_of_continuousOn
    (hc.mono (sdiff_subset_sdiff_right hYL))).bddAbove
  filter_upwards [eventually_gt_atTop (B+3)] with s hs
  obtain ⟨V,hV,hVo,hYV⟩ := mem_nhdsSet.mp
    (eventually_inf_principal.mp (ht.eventually (eventually_gt_atTop (s+3))))
  have hR : (T ∪ L) \ V ⊆ range p := by
    rw [show range p = U \ Y from Subtype.range_val]
    exact sdiff_subset_sdiff (union_subset hTU hLU) hYV
  have hk : IsCompact (p ⁻¹' ((T ∪ L) \ V)) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [image_preimage_eq_of_subset hR]
      exact (hT.union hL).diff hVo)
  have low (x : ↥(U \ Y)) (hx : f (p x) ≤ s+3) : p x ∉ V :=
    fun h' => hx.not_gt (hV h' x.property.2)
  refine ⟨_,hk,?_,?_⟩
  · intro x hx he
    exact hT' _ x.property (fun h' => hx ⟨Or.inl h', low x (he.trans (by linarith))⟩)
  intro x hx
  have hb : |f (p x) - s| ≤ 3 := hx
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  refine ⟨Or.inr (interior_subset ?_),low x (by linarith)⟩
  by_contra h'
  have : f (p x) ≤ B := hB ⟨p x,⟨subset_closure x.property.1,h'⟩,rfl⟩
  linarith

end DivisorNeighborhoods.Lecture
