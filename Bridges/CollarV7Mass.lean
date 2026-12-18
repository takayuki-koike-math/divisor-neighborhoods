module

public import Bridges.CollarV7Forms
public import Bridges.EdgeOverMass

/-!
# From the common model to the conclusion of Lemma 4.2

Use the matrix inequalities just obtained from the same local forms.
The mass integral has no assumed finiteness. The endpoint keeps the
volume of the escaping band.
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

theorem FixedForms.mass (hne : D ≠ 0) (hn : 2 ≤ n) {hO : supportOf A D ⊆ O}
    {w : Fundamental.PositiveForm (Atlas.open_pure h O)} (hw : w.Kahler)
    {hY : IsCompact (supportOf A D)} {ho : IsOpen V}
    (hi : Shrink.inside O (supportOf A D) ⊆ V) (hK : IsCompact (closure V))
    (dom : CommonDomain h hd w V ho hY hO) (d : FixedForms h hd w V ho hY hO v)
    {m₀ m : (lineOver A D O).data.Metric} (he : smallOver h hd w.metric m₀ m μ) :
    let g := Atlas.open_pure h O
    letI := g.charted
    let Y := Shrink.inside O (supportOf A D)
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ v (V \ Y) →
    Plurisubharmonic g v (V \ Y) → 0 ≤ β →
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y,
      0 ≤ v x ∧ v x ≤ B * radiusOver O hd m₀ x ^ (-β)) →
    β + 1 ≤ (μ : ℝ) → MassConclusion g w.metric v V Y := by
  intro g
  let := g.charted
  let := g.complex ∞
  let P := (lineOver A D O).data
  let := Native.group P
  let := Native.normed P
  intro Y hs hp hβ hg hgap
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
  have hemb : Topology.IsOpenEmbedding p := (ho.sdiff hY'.isClosed).isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace Z := hemb.locallyCompactSpace
  obtain ⟨hu,⟨Ω,hΩ⟩,_⟩ := dom
  have hΩ' : Ω.sectionForm = toSection w.metric.form :=
    hΩ.trans (congrArg toSection ((Fundamental.remark_2_6 g).apply_symm_apply w).symm)
  refine ⟨hu,?_⟩
  intro ν hν
  have hv : Ω.IsVolume p ν := (volume_iff w.metric Ω hΩ').mp
    ((volume_iff_law hemb w.metric (w.kahler_iff.mp hw) (by omega) hK
      (fun x => subset_closure x.property.1)).mpr hν)
  obtain ⟨χ,hχ,hc⟩ := Mass.exists_smooth_cutoff
  have hband := ((d Ω hΩ ν hν m).2 χ hc hχ).2.2 m₀ μ β he hp hβ hg
  let f := weightOver O hd m
  have ew : matrixField Ω.toBackground p = w.metric.val ∘ p :=
    funext fun x => metric_covariant w.metric (p x) Ω hΩ'
  have ec : hessianMatrix n f ∘ p = (fun x => matrix11 (chernAt g m x)) ∘ p := by
    funext x
    change hessianMatrix n (weightOver O hd m) (p x) = matrix11 (chernAt g m (p x))
    rw [chern_over h O hd m x.property.2,ddcu,levi_matrix]
    rfl
  rw [← ew,← ec] at hband
  have hm : Measurable (f ∘ p) := by
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (smooth_over h O hd m x.property.2).continuous.comp (continuous_subtypeVal.continuousAt)
  have hu' := (smooth_psh_iff g (ho.sdiff hY'.isClosed)).mpr ⟨hs,hp⟩
  have hr : Regular (H n) p v := fun x => hu'.at_point (ho.sdiff hY'.isClosed) x.property
  have hz := zero_of_uniform Ω hn hv continuous_subtypeVal hr
    (fun x => hu'.semipos _ x.property) hm hχ hband hgap
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mass_transfer w.metric hn Ω hΩ' hr hz
  refine ⟨h₁,h₂,h₃,?_⟩
  intro x hx
  obtain ⟨hsq,hx'⟩ := h₄ ⟨x,hx⟩
  change (complexHessian n v x).rank ≤ 1 at hx'
  refine ⟨hsq,hx',?_⟩
  intro j hj
  have hlt : (complexHessian n v x).rank < j := lt_of_le_of_lt hx' hj
  refine ⟨(ddcu_power_iff v x j).mpr hlt,?_⟩
  intro c hc' hxc
  have hv' : SmoothAt (H n) v x := hr ⟨x,hx⟩
  have hv'' : SmoothAt (H n) v (c.symm (c x)) := by rwa [c.left_inv hxc]
  have ht := (hessian_tests g hc' (c.map_source hxc) hv'').2
  rw [c.left_inv hxc,← hessian_rank hv'] at ht
  rwa [levi_power_iff,ht]

end DivisorNeighborhoods.VersionSeven
