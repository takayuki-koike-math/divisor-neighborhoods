module

public import Bridges.EdgeOverData

/-!
# Lemma 4.2 on a Kähler neighborhood with local ANNS metrics

Both Hermitian metrics live on O. The only estimates at the support are
the one-sided growth condition and the normalized curvature bound.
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

theorem lemma_4_2_over (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (ho : IsOpen V) (hi : Shrink.inside O (supportOf A D) ⊆ V)
    (hK : IsCompact (closure V)) (m₀ m : (lineOver A D O).data.Metric)
    (he : smallOver h hd w.metric m₀ m μ) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v (V \ Y) →
    Plurisubharmonic g v (V \ Y) → OuterCondition g v V Y → 0 ≤ β →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, v x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
    β + 1 ≤ (μ : ℝ) → MassConclusion g w.metric v V Y := by
  intro g
  let := g.charted
  let := g.complex ∞
  have : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace (H n) O
  have : SigmaCompactSpace O := inferInstance
  intro Y hs hp hz hb hg hgap
  let P := ↥(V \ Y)
  let p := (Subtype.val : P → O)
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let F := WeilFrames.choose A hd
  let L := F.openLineCharts h O
  let R := L.reference m
  let R₀ := L.reference m₀
  have ha := w.kahler_iff.mp hw
  obtain ⟨Ω,hΩ⟩ := ((Lecture.kahler_iff w.metric).mp ha).realize
  have hY' := Shrink.compact hO hY
  have hne' := Shrink.nonempty hO (support_nonempty A hne)
  have hv' := (smooth_psh_iff g (ho.sdiff hY'.isClosed)).mpr ⟨hs,hp⟩
  have houter := (outer_iff g (ho.sdiff hY'.isClosed) hs).mp hz
  have hc := (F.smallOver_reference h O m w.metric m₀ Ω hΩ).mp he
  let G := F.localEquations h O
  rw [show radiusOver O hd m₀ = _ from F.radius_local h O m₀] at hg
  obtain ⟨hv,hm⟩ := lemma_4_2_upper (F.localCover h O) Ω G R₀ R hn hY' hne'
    ho hi hK hv' houter hb hg hc hgap
  have : Nonempty P := (G.puncture_nonempty (F.localCover h O) hne' ho hi).to_subtype
  have hemb : Topology.IsOpenEmbedding p := (ho.sdiff hY'.isClosed).isOpenEmbedding_subtypeVal
  have hvol (ν : Measure P) : VolumeLaw (p := p) w.metric ν ↔ Ω.IsVolume p ν :=
    (volume_iff_law hemb w.metric ha (by omega) hK (fun x => subset_closure x.property.1)).symm.trans
      (volume_iff w.metric Ω hΩ)
  refine ⟨?_,?_⟩
  · obtain ⟨ν,hν,hunique⟩ := hv
    exact ⟨ν,(hvol ν).mpr hν,fun η hη => hunique η ((hvol η).mp hη)⟩
  intro ν hν
  have hr : Regular (H n) p v := fun x => hv'.at_point (ho.sdiff hY'.isClosed) x.property
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mass_transfer w.metric hn Ω hΩ hr (hm ν ((hvol ν).mp hν))
  refine ⟨h₁,h₂,h₃,?_⟩
  intro x hx
  obtain ⟨hsq,hx'⟩ := h₄ ⟨x,hx⟩
  change (complexHessian n v x).rank ≤ 1 at hx'
  refine ⟨hsq,hx',?_⟩
  intro j hj
  have hlt : (complexHessian n v x).rank < j := lt_of_le_of_lt hx' hj
  refine ⟨(ddcu_power_iff v x j).mpr hlt,?_⟩
  intro c hc' hxc
  have hu' : SmoothAt (H n) v x := hr ⟨x,hx⟩
  have hu'' : SmoothAt (H n) v (c.symm (c x)) := by rwa [c.left_inv hxc]
  have ht := (hessian_tests g hc' (c.map_source hxc) hu'').2
  rw [c.left_inv hxc, ← hessian_rank hu'] at ht
  rwa [levi_power_iff,ht]

end DivisorNeighborhoods.VersionSeven
