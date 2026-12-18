module

public import Bridges.EdgeFourOne
public import Bridges.EdgeUpper
public import Bridges.OpenPowers
public import Bridges.LectureMass

/-!
# Lemma 4.2 on the ANNS Cartier line

The only hypothesis about the auxiliary metric is an estimate on its
normalized Chern form. A local one-sided power bound is sufficient.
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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}


open MeasureTheory Exterior
variable {u : X → ℝ} {Y : Set X} {μ : ℕ}

include h in
/-- Any smooth ANNS metric on [D] gives the same power condition. -/
theorem canonical_power (hY : IsCompact (supportOf A D))
    (m₀ : (WeilFrames.line A D).data.Metric) :
    WeilPower A D u β ↔ ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured (supportOf A D),
      u x ≤ B * sectionRadius hd m₀ x ^ (-β) := by
  let := h.charted
  let := h.complex ∞
  let F := WeilFrames.choose A hd
  rw [show sectionRadius hd m₀ = _ from F.section_radius_reference h m₀]
  exact F.power_iff h hY _

/-- Near the outer boundary allow a pluriharmonic function bounded below. -/
def OuterCondition (h : A.Pure n) (u : X → ℝ) (U Y : Set X) : Prop :=
  letI := h.charted
  ∃ (c : ℝ) (T : Set X), IsCompact T ∧ T ⊆ U ∧
    ∀ x ∈ U \ Y, x ∉ T → c ≤ u x ∧ ddcu n u x = 0

omit [T2Space X] [SecondCountableTopology X] in
theorem outer_iff (hU : IsOpen (U \ Y)) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
      (OuterCondition h u U Y ↔ OuterLevi (H n) u U Y) := by
  let := h.charted
  intro hs
  have he (x : X) (hx : x ∈ U \ Y) : ddcu n u x = 0 ↔ levi (H n) u x = 0 := by
    have hf : SmoothAt (H n) u x := Coordinates.smooth_pull (hs.contMDiffAt (hU.mem_nhds hx))
    have ht : Bidegree.ofType 1 1 (ddcu n u x) := ofType_iff.mpr (complexLevi_mem _ _)
    have hh : Bidegree.realize11 (ddcu n u x) = levi (H n) u x :=
      put_injective ((realize_type11 ht).symm.trans (realize_ddc hf.two))
    rw [← realize11_zero_iff ht,hh]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx =>
      forall_congr' fun _ => and_congr_right fun _ => he x hx

/-- The ordinary integral, the nonnegative integral, and all powers at
every point in every admitted chart. -/
def MassConclusion (a : Fundamental.Metric h) (u : X → ℝ) (U Y : Set X) : Prop :=
  letI := h.charted
  let P := ↥(U \ Y)
  letI : MeasurableSpace P := borel P
  (∃! ν : Measure P, VolumeLaw (p := Subtype.val) a ν) ∧
    ∀ ν : Measure P, VolumeLaw (p := Subtype.val) a ν →
      (∫⁻ x, ENNReal.ofReal (squareRatio a u x.val) ∂ν) = 0 ∧
      Integrable (squareRatio a u ∘ Subtype.val) ν ∧
      (∫ x, squareRatio a u x.val ∂ν) = 0 ∧
      ∀ x ∈ U \ Y, square a u x = 0 ∧ (complexHessian n u x).rank ≤ 1 ∧
        ∀ j : ℕ, 2 ≤ j → ddcu n u x ^ j = 0 ∧
          ∀ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ → x ∈ c.source →
            complexLevi (u ∘ c.symm) (c x) ^ j = 0

theorem lemma_4_2_chern (hne : D ≠ 0) (hn : 2 ≤ n)
    (w : Fundamental.PositiveForm h) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U)
    (hK : IsCompact (closure U)) (m₀ m : (WeilFrames.line A D).data.Metric)
    (he : smallChern h hd w.metric m₀ m μ) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    Plurisubharmonic h u (U \ Y) → OuterCondition h u U Y →
    0 ≤ β → WeilPower A D u β → β + 1 ≤ (μ : ℝ) →
      MassConclusion h w.metric u U Y := by
  let := h.charted
  let := h.complex ∞
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  have : SigmaCompactSpace X := inferInstance
  intro Y hs hp hz hb hg hgap
  let P := ↥(U \ Y)
  let p := (Subtype.val : P → X)
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let F := WeilFrames.choose A hd
  let R := (F.lineCharts h).reference m
  let R₀ := (F.lineCharts h).reference m₀
  have ha := w.kahler_iff.mp hw
  obtain ⟨Ω,hΩ⟩ := ((Lecture.kahler_iff w.metric).mp ha).realize
  have hu := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have houter := (outer_iff h (hU.sdiff hY.isClosed) hs).mp hz
  have hc := (F.smallChern_iff h m₀ m w.metric Ω hΩ).mp he
  have hpow := (F.power_iff h hY R₀).mp hg
  let G := F.frames.equations h
  obtain ⟨hv,hm⟩ := lemma_4_2_upper F.cover Ω G R₀ R hn hY (support_nonempty A hne)
    hU hy hK hu houter hb hpow hc hgap
  have : Nonempty P := (G.puncture_nonempty F.cover (support_nonempty A hne) hU hy).to_subtype
  have ho : Topology.IsOpenEmbedding p := (hU.sdiff hY.isClosed).isOpenEmbedding_subtypeVal
  have hvol (ν : Measure P) : VolumeLaw (p := p) w.metric ν ↔ Ω.IsVolume p ν :=
    (volume_iff_law ho w.metric ha (by omega) hK (fun x => subset_closure x.property.1)).symm.trans
      (volume_iff w.metric Ω hΩ)
  refine ⟨?_,?_⟩
  · obtain ⟨ν,hν,hunique⟩ := hv
    exact ⟨ν,(hvol ν).mpr hν,fun η hη => hunique η ((hvol η).mp hη)⟩
  intro ν hν
  have hr : Regular (H n) p u := fun x => hu.at_point (hU.sdiff hY.isClosed) x.property
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mass_transfer w.metric hn Ω hΩ hr (hm ν ((hvol ν).mp hν))
  refine ⟨h₁,h₂,h₃,?_⟩
  intro x hx
  obtain ⟨hsq,hx'⟩ := h₄ ⟨x,hx⟩
  change (complexHessian n u x).rank ≤ 1 at hx'
  refine ⟨hsq,hx',?_⟩
  intro j hj
  have hlt : (complexHessian n u x).rank < j := lt_of_le_of_lt hx' hj
  refine ⟨(ddcu_power_iff u x j).mpr hlt,?_⟩
  intro c hc' hxc
  have hu' : SmoothAt (H n) u x := hr ⟨x,hx⟩
  have hu'' : SmoothAt (H n) u (c.symm (c x)) := by rwa [c.left_inv hxc]
  have ht := (hessian_tests h hc' (c.map_source hxc) hu'').2
  rw [c.left_inv hxc, ← hessian_rank hu'] at ht
  rwa [levi_power_iff,ht]

end DivisorNeighborhoods.VersionSeven
