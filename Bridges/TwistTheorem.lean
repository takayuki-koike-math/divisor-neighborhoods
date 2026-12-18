module

public import Bridges.TwistRestriction
public import Bridges.OpenPowers

/-!
# The obstruction for the actual Cartier class

In these statements one first forms the divisor sheaf on X, then
pulls it back along the closed inclusion. The Kähler form need only
be defined on an open neighborhood of the support.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport classOn unitaryClasses cartierOn)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


include hd in
/-- Obstruction formulated entirely in the Picard groups of the
infinitesimal neighborhoods, uniformly over all flat comparisons. -/
theorem theorem_1_3_1_cartier (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let K := Ideals.orderFor (mMax D hY) (exponent β)
    1 ≤ K ∧ ∀ k ≥ K, classOn A D k ∉ unitaryClasses h (supportAnalytic A D) k := by
  let := h.charted
  intro Y hs hp ht hb hg hr K
  obtain ⟨hk',hf⟩ := theorem_1_3_1_near_Pic h hd hne hk hY hU hu hs hp ht hb hg hr
  exact ⟨hk',fun k hle e => hf k hle ((Line.classOn_mem_iff h hd k).mp e)⟩

include hd in
/-- At the first failure the restricted class leaves the set of all
unitary classes. This version takes the order-zero assumption in Pic. -/
theorem first_nonflat_cartier (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    classOn A D 0 ∈ unitaryClasses h (supportAnalytic A D) 0 →
    ∃! l : ℕ, 1 ≤ l ∧ l ≤ Ideals.orderFor (mMax D hY) (exponent β) ∧
      ∀ k, classOn A D k ∈ unitaryClasses h (supportAnalytic A D) k ↔ k < l := by
  let := h.charted
  intro Y hs hp ht hb hg hr h₀
  have he := (Line.flatNear_zero h hd hY).mp ((Line.classOn_mem_iff h hd 0).mp h₀)
  simp_rw [Line.classOn_mem_iff h hd]
  exact first_nonflat_near h hd hne hk hY hU hu hs hp ht hb hg hr he

include hd in
/-- Form version. A nonzero exterior square arbitrarily near the
support excludes an isomorphism of the pulled-back sheaf with any
unitary flat restriction, starting at the stated order. -/
theorem obstruction_cartier (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∃ᶠ x in punctured Y, ddcu n Φ x ^ 2 ≠ 0) →
    ∀ μ : ℕ, β + 1 ≤ (μ : ℝ) →
      ∀ k ≥ Ideals.orderFor (mMax D hY) μ,
        ¬ FlatNear h (supportAnalytic A D) k (cartierOn A D k) := by
  let := h.charted
  intro Y hs hp ht hb hg he μ hμ k hle e
  exact obstruction_of_power h hd hne hk hY hU hu hs hp ht hb hg he μ hμ k hle
    ((Line.cartier_flat_iff h hd k).mp e)

include hd in
/-- An invertible sheaf with the Picard class of the comparison has no
generator at all at a sufficiently large order, independently of the
choice of representative or of the prescribed value on Y. -/
theorem no_generator_cartier (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hu : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
    Plurisubharmonic h Φ (U \ Y) →
    Tendsto Φ (punctured Y) atTop → 0 < β → WeilPower A D Φ β →
    (∀ x ∈ U \ Y, 2 ≤ (complexHessian n Φ x).rank) →
    let K := Ideals.orderFor (mMax D hY) (exponent β)
    ∀ k ≥ K, ∀ {I : Type} {V : I → Set X} (ho : ∀ i, IsOpen (V i)) (hc : Y ⊆ ⋃ i, V i)
      (b : Ueda.Flat.Cocycle V),
      let C := Line.Frames.space (Neighborhood.ideal A Y k)
      ∀ (P : ANNS.ChapterII.Ringed.Modules.Mod C) (hi : ANNS.ChapterII.Ringed.Modules.Invertible P),
        ANNS.ChapterII.Ringed.Descent.lineClass P hi =
          classOn A D k - Line.unitaryClass h ho b (supportAnalytic A D) hc k →
        ¬ ∃ τ : Line.H0 P, Line.Generates τ := by
  let := h.charted
  intro Y hs hp ht hb hg hr K k hle I V ho hc b C P hi he hz
  have hn := (theorem_1_3_1_cartier h hd hne hk hY hU hu hs hp ht hb hg hr).2 k hle
  refine hn ⟨I,V,ho,hc,b,sub_eq_zero.mp (he.symm.trans ?_)⟩
  have hi' := (Line.trivial_iff (M := P)).mpr hz
  rw [← ANNS.ChapterII.Ringed.Descent.unit_class C]
  exact (ANNS.ChapterII.Ringed.Descent.class_eq_iff _ _).mpr
    (hi'.map fun e => e.symm)

end DivisorNeighborhoods.VersionSeven
