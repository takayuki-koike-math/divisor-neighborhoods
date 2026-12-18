module

public import Bridges.CollarV7Uniform
public import Bridges.EdgeOverData

/-!
# A common integration model for a Kähler neighborhood and a Cartier line

The background and the domain determine the measure. The construction
uses all smooth ANNS metrics on the pulled-back line simultaneously.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic FlatNear onDivisor FlatOnSupport)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

open MeasureTheory Exterior
variable {u : X → ℝ} {Y : Set X} {μ : ℕ}

variable {O : TopologicalSpace.Opens X} {V : Set O} {v : O → ℝ}

open Bundle ANNS.HermitianMetric

/-- In particular this data requires no test function. -/
def CommonDomain (w : Fundamental.PositiveForm (Atlas.open_pure h O))
    (V : Set O) (ho : IsOpen V) (hY : IsCompact (supportOf A D)) (hO : supportOf A D ⊆ O) : Prop :=
  let g := Atlas.open_pure h O
  letI := g.charted
  letI := g.complex ∞
  let P := (lineOver A D O).data
  letI := Native.group P
  letI := Native.normed P
  let Y := Shrink.inside O (supportOf A D)
  let Z := ↥(V \ Y)
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  letI : SigmaCompactSpace Z := domain_sigma_ANNS g (ho.sdiff (Shrink.compact hO hY).isClosed)
  let p : Z → O := Subtype.val
  (∃! ν : Measure Z, VolumeLaw (p := p) w.metric ν) ∧
  (∃ Ω : Kahler.Form (H n) O, Ω.sectionForm = toSection w) ∧
  ∀ Ω : Kahler.Form (H n) O, Ω.sectionForm = toSection w →
    ∀ ν : Measure Z, VolumeLaw (p := p) w.metric ν →
      CommonModel Ω p ν (overMetric (A := A) (D := D) O) (sectionOver hd O)

theorem pullback_region
    (ho : IsOpen V) (hi : Shrink.inside O (supportOf A D) ⊆ V) (hK : IsCompact (closure V)) :
    let P := (lineOver A D O).data
    letI := Native.group P
    letI := Native.normed P
    let Y := Shrink.inside O (supportOf A D)
    Region (sectionOver hd O) (Subtype.val : ↥(V \ Y) → O) (closure V) := by
  intro P
  let := Native.group P
  let := Native.normed P
  intro Y
  let p := (Subtype.val : ↥(V \ Y) → O)
  have he : {x | sectionOver hd O x = 0} ∪ range p = V := by
    rw [← over_zero O hd,show range p = V \ Y from Subtype.range_val,union_sdiff_self,
      union_eq_self_of_subset_left hi]
  refine ⟨Topology.IsEmbedding.subtypeVal,?_,he.symm ▸ ho,hK,fun x => subset_closure x.property.1⟩
  exact fun x hx => x.property.2 (by change p x ∈ Y; rw [show Y = _ from over_zero O hd];exact hx)

theorem common_domain (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (ho : IsOpen V) (hi : Shrink.inside O (supportOf A D) ⊆ V)
    (hK : IsCompact (closure V)) : CommonDomain h hd w V ho hY hO := by
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  let P := (lineOver A D O).data
  let := Native.group P
  let := Native.normed P
  let Y := Shrink.inside O (supportOf A D)
  let Z := ↥(V \ Y)
  let p := (Subtype.val : Z → O)
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have hY' := Shrink.compact hO hY
  have : SigmaCompactSpace Z := domain_sigma_ANNS g (ho.sdiff hY'.isClosed)
  have : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace (H n) O
  let F := WeilFrames.choose A hd
  have : Nonempty Z := ((F.localEquations h O).puncture_nonempty (F.localCover h O)
    (Shrink.nonempty hO (support_nonempty A hne)) ho hi).to_subtype
  have r := pullback_region hd ho hi hK
  have hemb : Topology.IsOpenEmbedding p := (ho.sdiff hY'.isClosed).isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace Z := hemb.locallyCompactSpace
  have ha := w.kahler_iff.mp hw
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff w.metric).mp ha).realize
  have hvol (ν : Measure Z) : VolumeLaw (p := p) w.metric ν ↔ Ω.IsVolume p ν :=
    (volume_iff_law hemb w.metric ha (by omega) hK r.inside).symm.trans (volume_iff w.metric Ω he)
  have hw' : w.metric.form = w := (Fundamental.remark_2_6 g).apply_symm_apply _
  refine ⟨?_,⟨Ω,he.trans (congrArg toSection hw')⟩,?_⟩
  · obtain ⟨ν,hν,hunique⟩ := Ω.exists_unique_volume (by rw [dimension]; omega) hemb hK r.inside
    exact ⟨ν,(hvol ν).mpr hν,fun η hη => hunique η ((hvol η).mp hη)⟩
  intro Ω' hΩ' ν hν
  have hv : Ω'.IsVolume p ν := (volume_iff w.metric Ω'
    (hΩ'.trans (congrArg toSection hw'.symm))).mp
      ((volume_iff_law hemb w.metric ha (by omega) hK r.inside).mpr hν)
  have hy' : IsCompact {x | sectionOver hd O x = 0} := by rw [← over_zero O hd]; exact hY'
  exact commonModel_of_volume Ω' hn hv r hy' (over_continuous h O hd) _
    (fun m x => smooth_over h O hd m x.property.2)

end DivisorNeighborhoods.VersionSeven
