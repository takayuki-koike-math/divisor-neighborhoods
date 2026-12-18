module

public import Bridges.EdgeNeighborhood

/-!
# From the Chern matrix band estimates to the mass conclusion

We use the volume law in the actual Kähler neighborhood, with the
coefficient estimates obtained for the pullback of [D]. The matrix
formulas enter before taking an integral or assuming integrability.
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


open scoped Lecture.Native
variable {O : TopologicalSpace.Opens X}

theorem ChernDataOn.mass (hne : D ≠ 0) (hn : 2 ≤ n)
    {hO : supportOf A D ⊆ O} {w : Fundamental.PositiveForm (Atlas.open_pure h O)} (hw : w.Kahler)
    {hY : IsCompact (supportOf A D)} {hU : IsOpen U} (hy : supportOf A D ⊆ U)
    (hK : IsCompact (closure U)) (huO : closure U ⊆ O) (d : ChernDataOn h w U u hU hY hO hd)
    {m₀ m : (line A D).data.Metric} (he : smallOn h hd w.metric m₀ m μ) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
    Plurisubharmonic h u (U \ Y) → 0 ≤ β → (∀ᶠ x in punctured Y, 0 ≤ u x) →
    WeilPower A D u β → β + 1 ≤ (μ : ℝ) →
      MassConclusion (Atlas.open_pure h O) w.metric (u ∘ Subtype.val)
        (Shrink.inside O U) (Shrink.inside O Y) := by
  let := h.charted
  let := h.complex ∞
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  let := Native.group (line A D).data
  let := Native.normed (line A D).data
  intro Y hu hp hβ hpos hg hgap
  let F := WeilFrames.choose A hd
  have hY' := Shrink.compact hO hY
  have ho : IsOpen (Shrink.inside O U) := hU.preimage continuous_subtypeVal
  have hc : IsCompact (closure (Shrink.inside O U)) :=
    (Shrink.compact huO hK).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hx => subset_closure hx) (isClosed_closure.preimage continuous_subtypeVal))
  have hne' : (Shrink.inside O U \ Shrink.inside O Y).Nonempty := by
    obtain ⟨x,hx⟩ := (F.frames.equations h).puncture_nonempty F.cover
      (support_nonempty A hne) hU hy
    exact ⟨⟨x,huO (subset_closure hx.1)⟩,hx⟩
  have hr (x : X) (hx : x ∈ U \ Y) : SmoothAt (H n) u x :=
    Coordinates.smooth_pull (hu.contMDiffAt ((hU.sdiff hY.isClosed).mem_nhds hx))
  have hr' (x : O) (hx : x ∈ Shrink.inside O U \ Shrink.inside O Y) :
      SmoothAt (H n) (u ∘ Subtype.val) x := (Native.open_jet h u x).1.mpr (hr x.val hx)
  have hps := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hu,hp⟩
  let Z := ↥(Shrink.inside O U \ Shrink.inside O Y)
  let p : Z → O := Subtype.val
  let q : Z → X := Subtype.val ∘ p
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have : Nonempty Z := hne'.to_subtype
  have : SigmaCompactSpace Z := domain_sigma_ANNS g (ho.sdiff hY'.isClosed)
  have : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace (H n) O
  have : SigmaCompactSpace O := inferInstance
  have hemb : Topology.IsOpenEmbedding p := (ho.sdiff hY'.isClosed).isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace Z := hemb.locallyCompactSpace
  obtain ⟨hex,ha⟩ := d
  refine ⟨hex,?_⟩
  intro ν hν
  obtain ⟨Ω,hΩ,hall⟩ := ha ν hν
  have hΩ' : Ω.sectionForm = toSection w.metric.form :=
    hΩ.trans (congrArg toSection (Fundamental.remark_2_6 g |>.apply_symm_apply w).symm)
  have hv : Ω.IsVolume p ν := (volume_iff w.metric Ω hΩ').mp
    ((volume_iff_law hemb w.metric (w.kahler_iff.mp hw) (by omega) hc
      (fun x => subset_closure x.property.1)).mpr hν)
  obtain ⟨χ,hχ,hc'⟩ := Mass.exists_smooth_cutoff
  have hb := ((hall m χ hc' hχ).2.2 m₀ μ β he hp hβ hpos hg).2
  let f := logNorm hd m
  have e₁ : hessianMatrix n (u ∘ Subtype.val) ∘ p = hessianMatrix n u ∘ q :=
    funext fun z => (Native.open_matrices h u (p z) (hr _ z.property)).1
  have e₂ : hessianMatrix n (f ∘ Subtype.val) ∘ p = chernMatrix h m ∘ q :=
    funext fun z => (Native.open_matrices h f (p z) (weight_regular h m hd z.property.2)).1.trans
      (hessian_chern h hd m z.property.2)
  have e₃ : gradientMatrix n (f ∘ Subtype.val) ∘ p = gradientMatrix n f ∘ q :=
    funext fun z => (Native.open_matrices h f (p z) (weight_regular h m hd z.property.2)).2
  have e : matrixField Ω.toBackground p = w.metric.val ∘ p := funext fun x =>
    metric_covariant w.metric (p x) Ω hΩ'
  rw [← e,← e₁,← e₂,← e₃] at hb
  have hm : Measurable ((f ∘ Subtype.val) ∘ p) := by
    apply (Metric.continuous_logWeight (metricOn O m) (canonicalOn hd O) p
      (WeilFrames.continuous_on hd O) continuous_subtypeVal _).measurable
    exact fun x hx => x.property.2 ((canonical_zero A hd (q x)).mp hx)
  let v := (u ∘ Subtype.val : O → ℝ)
  have hr'' : Regular (H n) p v := fun z => hr' (p z) z.property
  have hz := zero_of_uniform Ω hn hv continuous_subtypeVal hr'' (fun z t => by
    rw [show levi (H n) v (p z) = levi (H n) u (q z) from (Native.open_jet h u (p z)).2.2]
    exact hps.semipos _ z.property t) hm hχ hb hgap
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mass_transfer w.metric hn Ω hΩ' hr'' hz
  refine ⟨h₁,h₂,h₃,?_⟩
  intro x hx
  obtain ⟨hsq,hx'⟩ := h₄ ⟨x,hx⟩
  change (complexHessian n v x).rank ≤ 1 at hx'
  refine ⟨hsq,hx',?_⟩
  intro j hj
  have hlt : (complexHessian n v x).rank < j := lt_of_le_of_lt hx' hj
  refine ⟨(ddcu_power_iff v x j).mpr hlt,?_⟩
  intro c had hxc
  have hv' : SmoothAt (H n) v x := hr' x hx
  have hv'' : SmoothAt (H n) v (c.symm (c x)) := by rwa [c.left_inv hxc]
  have ht := (hessian_tests g had (c.map_source hxc) hv'').2
  rw [c.left_inv hxc,← hessian_rank hv'] at ht
  change complexLevi (v ∘ c.symm) (c x) ^ j = 0
  rwa [levi_power_iff,ht]

end DivisorNeighborhoods.VersionSeven
