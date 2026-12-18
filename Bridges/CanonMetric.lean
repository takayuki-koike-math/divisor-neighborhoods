module

public import Bridges.CanonBounds
public import Bridges.TwistRestriction
public import Bridges.OpenCriterion

/-!
# Lemma 4.1 from a single Picard membership on the ambient space

Take any smooth Hermitian metric on any open neighborhood of Y. The
auxiliary metric on the divisor can be left on X. The estimates are
in ANNS coordinates on the smaller open set.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


/-- The full three estimates with arbitrary Hermitian background, without
closedness, a metric extension, an infinite system of lifts, or a
choice of generating section on the reduced space. -/
theorem lemma_4_1_cartier (hne : D ≠ 0)
    (hY : IsCompact (supportOf A D)) {μ : ℕ} (hμ : 0 < μ)
    {O : TopologicalSpace.Opens X} (hO : supportOf A D ⊆ O)
    (a : Fundamental.Metric (Atlas.open_pure h O))
    (he : let k := Ideals.orderFor (mMax D hY) μ
          Line.classOn A D k ∈ Line.unitaryClasses h (supportAnalytic A D) k) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let L := F.frames.bundle h
    let G := F.frames.equations h
    ∀ H₀ : Reference L, ∃ Hμ : Reference L, estimates a (Shrink.inside O (supportOf A D))
      (Hμ.weight F.cover G ∘ Subtype.val) (H₀.radius F.cover G ∘ Subtype.val) μ := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro F L G H₀
  let k := Ideals.orderFor (mMax D hY) μ
  obtain ⟨I,V,ho,hc,b,hb⟩ := (Line.classOn_mem_iff h hd k).mp he
  obtain ⟨τ,⟨jet⟩⟩ := (Line.iso_iff h (supportAnalytic A D) (Line.covers_support F)
    k L ho hc b).mp hb
  let p := Line.divisorCommon h hd ho hc b
  let R := EqualNormRefinement.comparison L p Prod.snd (fun _ _ hi => hi.2)
  obtain ⟨B,_,hB⟩ := F.jet_data h hY hne
  obtain ⟨Hμ,hbnd⟩ := Shrink.metric F.cover hO (openBackground h a) G H₀ hY hB
    R p.covers τ hμ jet
  refine ⟨Hμ,(open_estimates h a ?_).mpr hbnd⟩
  intro x hx
  rw [← Shrink.weight O F.cover G Hμ]
  exact (Shrink.reference O Hμ).weight_smooth (Shrink.covers O F.cover)
    (Shrink.equations O G) hx

end DivisorNeighborhoods.VersionSeven
