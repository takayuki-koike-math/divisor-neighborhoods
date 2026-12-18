module

public import Bridges.LectureJetSections
public import Bridges.WeilRestriction

/-!
# Restriction of the very same sections to lower orders

The restriction on the ANNS closed spaces commutes with the jet map.
We also identify the ordinary stalk evaluation of each such section.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda CategoryTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

namespace Neighborhood
open WeilOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n j k : ℕ} (h : A.Pure n) {Y : Set X} (hy : AnalyticSubset A.object Y)
    {U V : Opens X}

def truncate (A : ComplexGeometry.Atlas X) (Y : Set X) (a : j ≤ k) (U : Opens X) :
    Ring A Y k U →+* Ring A Y j U :=
  pull (le (A := A) (Y := Y) a) U

theorem truncate_comp {l : ℕ} (b : l ≤ j) (a : j ≤ k) (s : Ring A Y k U) :
    truncate A Y b U (truncate A Y a U s) = truncate A Y (b.trans a) U s :=
  pull_trans (le a) (le b) s

theorem truncate_restrict (a : j ≤ k) (i : V ≤ U) (s : Ring A Y k U) :
    restrict A Y j i (truncate A Y a U s) = truncate A Y a V (restrict A Y k i s) := rfl

theorem truncate_ambient (a : j ≤ k) (f : A.Ring U) :
    truncate A Y a U ((ideal A Y k).restriction U f) = (ideal A Y j).restriction U f :=
  pull_ambient (le a) f

theorem sections_truncate (a : j ≤ k) (s : Ring A Y k U) :
    letI := h.charted
    letI := h.complex ∞
    sections h hy j U (truncate A Y a U s) =
      Formal.truncate Y a (slice Y U) (sections h hy k U s) := by
  let := h.charted
  let := h.complex ∞
  apply Subtype.ext
  funext p
  exact (point_truncate h hy a p.val (s.val ⟨pt hy k p.val,p.property⟩)).symm

theorem sections_germ (s : Ring A Y k U) (p : slice Y U) :
    letI := h.charted
    letI := h.complex ∞
    stalk h hy k p.val (germAt (ideal A Y k).object
      (U := (ideal A Y k).pre U) (x := pt hy k p.val) p.property s) =
      (sections h hy k U s).val p := by
  let := h.charted
  let := h.complex ∞
  let y : (ideal A Y k).pre U := ⟨pt hy k p.val,p.property⟩
  refine (congrArg (stalk h hy k p.val) (germ_section (ideal A Y k) s y)).trans ?_
  exact congrArg (point h hy k p.val) (((ideal A Y k).stalkQuotient (pt hy k p.val)).symm_apply_apply
    (s.val y))

end Neighborhood
end DivisorNeighborhoods.Lecture
