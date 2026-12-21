module

public import Bridges.TraceGTProofV7

/-!
# Flatness and a relatively compact locally pseudoconvex neighborhood

Use the same small sublevel component as in Theorem 1.1. Its frontier
is on a single positive level. In a unitary frame the holomorphic
equation gives a strict bound on the hull of every compact set, so the
hull cannot approach that frontier. The coordinate Stein neighborhood
controls the remaining boundary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X]

section Chart

open Oka.Stein

variable [ChartedSpace (H n) X] {V U : TopologicalSpace.Opens X}

/-- A strict bound for the local holomorphic equation on a compact set
extends to its hull without increasing the bound. -/
private theorem bound_hull {a : X → ℂ} {ε : ℝ}
    (ha : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ a U) (he : 0 < ε)
    (hlt : ∀ x ∈ V, x ∈ U → ‖a x‖ ^ 2 < ε)
    {K : Set ↥(V ⊓ U)} (hk : IsCompact K) :
    ∃ t : ℝ, t ^ 2 < ε ∧ ∀ x ∈ HolomorphicHull (H n) (V ⊓ U) K, ‖a x.val‖ ≤ t := by
  have hs : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ a (↑(V ⊓ U) : Set X) :=
    ha.mono inter_subset_right
  obtain ⟨t,ht,h⟩ : ∃ t : ℝ, t ^ 2 < ε ∧ ∀ x ∈ K, ‖a x.val‖ ≤ t := by
    rcases K.eq_empty_or_nonempty with hK|hK
    · exact ⟨0,by simpa,by simp [hK]⟩
    have hc : Continuous (fun y : ↥(V ⊓ U) => ‖a y.val‖) :=
      (hs.continuousOn.comp_continuous continuous_subtypeVal (fun y => y.property)).norm
    obtain ⟨y,_,hy⟩ := hk.exists_isMaxOn hK hc.continuousOn
    exact ⟨_,hlt _ y.property.1 y.property.2,fun x hx => hy hx⟩
  exact ⟨t,ht,fun x hx => hx a hs t h⟩

/-- A holomorphic modulus with a strict interior bound and equality on
the frontier cuts a Stein neighborhood into a Stein open set, even when
the open set was selected by taking a connected component. -/
private theorem stein_cut {a : X → ℂ} {ε : ℝ}
    (hu : SteinManifold (H n) U n) (ha : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ a U)
    (he : 0 < ε) (hlt : ∀ x ∈ V, x ∈ U → ‖a x‖ ^ 2 < ε)
    (hf : ∀ x ∈ frontier (V : Set X), x ∈ U → ‖a x‖ ^ 2 = ε) :
    SteinManifold (H n) (V ⊓ U) n := by
  refine ⟨?_,?_,?_⟩
  · intro K hk
    let i : ↥(V ⊓ U) → U := Set.inclusion (s := (↑(V ⊓ U) : Set X))
      (t := (U : Set X)) inter_subset_right
    have hi : Continuous i := continuous_subtypeVal.subtype_mk _
    obtain ⟨t,ht,hb⟩ := bound_hull ha he hlt hk
    let J := HolomorphicHull (H n) U (i '' K)
    let L := J ∩ {x : U | x.val ∈ closure (V : Set X) ∧ ‖a x.val‖ ≤ t}
    have hc : Continuous (fun x : U => ‖a x.val‖) :=
      (ha.continuousOn.comp_continuous continuous_subtypeVal (fun x => x.property)).norm
    have hL : IsCompact L :=
      (hu.convex _ (hk.image hi)).inter_right
        ((isClosed_closure.preimage continuous_subtypeVal).inter (isClosed_le hc continuous_const))
    let S := (Subtype.val : U → X) '' L
    have hS : S ⊆ (↑(V ⊓ U) : Set X) := by
      rintro _ ⟨x,⟨_,hcl,h⟩,rfl⟩
      refine ⟨?_,x.property⟩
      by_contra hx
      have hfr : x.val ∈ frontier (V : Set X) := ⟨hcl,fun h' => hx (interior_subset h')⟩
      exact ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans_lt ht).ne (hf x.val hfr x.property)
    have hcS : IsCompact ((Subtype.val : ↥(V ⊓ U) → X) ⁻¹' S) := by
      apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      rw [image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
      exact hL.image continuous_subtypeVal
    apply hcS.of_isClosed_subset
    · rw [← hull_eq]
      exact (manifold (H n) (V ⊓ U)).hull_closed _
    · intro x hx
      refine ⟨i x,⟨?_,subset_closure x.property.1,hb x hx⟩,rfl⟩
      intro f hf' r hr
      exact hx f (hf'.mono inter_subset_right) r (fun y hy => hr _ (mem_image_of_mem i hy))
  · intro x y hxy
    obtain ⟨f,hf',h⟩ := hu.separate ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩
      (fun h => hxy (Subtype.ext (congrArg (Subtype.val : U → X) h)))
    exact ⟨f,hf'.mono inter_subset_right,h⟩
  · intro x
    obtain ⟨e,hx,hc,hi⟩ := hu.charts ⟨x.val,x.property.2⟩
    exact ⟨e,hx,hc.mono inter_subset_right,hi⟩


variable [IsManifold 𝓘(ℂ,H n) ∞ X]

attribute [local instance] OnOpen.complexCharts OnOpen.complexStructure

/-- Transfer an equation from an open submanifold to the corresponding
open subset of the ambient manifold. -/
theorem descend_equation {Ω : TopologicalSpace.Opens X}
    {S : Set Ω} (ho : IsOpen S) {a : Ω → ℂ}
    (ha : ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ a S) :
    ∃ f : X → ℂ, ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ f (Subtype.val '' S) ∧
      ∀ y : Ω, f y.val = a y := by
  let f := Function.extend (Subtype.val : Ω → X) a (fun _ => 0)
  have hf : f ∘ Subtype.val = a := Function.extend_comp Subtype.val_injective _ _
  refine ⟨f,?_,fun y => congrFun hf y⟩
  rintro _ ⟨y,hy,rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  let c := chartAt (H n) y.val
  let d := chartAt (H n) y
  have hl : AnalyticAt ℂ (a ∘ d.symm) (c y.val) :=
    Coordinates.analytic_pull (ha.contMDiffAt (ho.mem_nhds hy))
  have hcy : y.val ∈ c.source := mem_chart_source _ _
  have hdy : c y.val ∈ d.target := d.map_source (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℂ,H n) 𝓘(ℂ,H n) ∞ c y.val :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hcy)
  apply (hl.contDiffAt.contMDiffAt.comp y.val hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hcy,
    (c.continuousAt hcy).eventually (d.open_target.eventually_mem hdy)] with u hu hz
  change f u = a (d.symm (c u))
  rw [← hf,Function.comp_apply,OnOpen.inverse Ω y hz,c.left_inv hu]

variable [T2Space X]

private theorem local_stein_level {Ω : TopologicalSpace.Opens X} {B : Set Ω}
    (hb : IsOpen B) (hk : IsCompact (closure B)) {ρ : Ω → ℝ} {ε : ℝ}
    (he : 0 < ε) (hlt : ∀ y ∈ B, ρ y < ε) (hf : ∀ y ∈ frontier B, ρ y = ε)
    (hl : ∀ x : Ω, ∃ S : Set Ω, IsOpen S ∧ x ∈ S ∧ ∃ a : Ω → ℂ,
      ContMDiffOn 𝓘(ℂ,H n) 𝓘(ℂ) ∞ a S ∧ ∀ z ∈ S, ‖a z‖ ^ 2 = ρ z) :
    LocallyPseudoconvex n ⟨Subtype.val '' B,Ω.isOpen.isOpenMap_subtypeVal B hb⟩ := by
  let V : TopologicalSpace.Opens X := ⟨Subtype.val '' B,Ω.isOpen.isOpenMap_subtypeVal B hb⟩
  have hcl : closure (V : Set X) ⊆ Subtype.val '' closure B :=
    closure_minimal (image_mono subset_closure) (hk.image continuous_subtypeVal).isClosed
  intro x hx
  obtain ⟨y,_,rfl⟩ := hcl hx.1
  obtain ⟨S,ho,hy,a,ha,hr⟩ := hl y
  obtain ⟨f,hf',heq⟩ := descend_equation ho ha
  let U : TopologicalSpace.Opens X := ⟨Subtype.val '' S,Ω.isOpen.isOpenMap_subtypeVal S ho⟩
  obtain ⟨T,ht,hsub,_,_,ht'⟩ := stein_coordinate (n := n) (U := U) y.val ⟨y,hy,rfl⟩
  have hloc (z : Ω) (hz : z.val ∈ T) : ‖f z.val‖ ^ 2 = ρ z := by
    obtain ⟨w,hw,he'⟩ := hsub hz
    rw [heq]
    exact hr z (Subtype.ext he' ▸ hw)
  refine ⟨T,ht,stein_cut (V := V) ht' (hf'.mono hsub) he ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩ hzt
    exact (hloc z hzt).trans_lt (hlt z hz)
  · intro u hu hut
    obtain ⟨z,hz,rfl⟩ := hcl hu.1
    refine (hloc z hut).trans (hf z ⟨hz,fun h => hu.2 ?_⟩)
    rw [V.isOpen.interior_eq]
    exact ⟨z,interior_subset h,rfl⟩

end Chart

variable [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure n)
    (D : Weil.Divisor A.object) (Ω : TopologicalSpace.Opens X)

/-- The neighborhood implication for class (β). Shrink the given flat
neighborhood by taking the component of a small sublevel containing the
support. Avoiding one point outside the divisor ensures nonempty exterior
even for a compact ambient manifold. -/
theorem pseudoconvex_of_flat (hdD : Weil.Effective D)
    (hk : IsCompact (Lecture.supportOf A D)) (hy : IsConnected (Lecture.supportOf A D))
    (hi : Lecture.supportOf A D ⊆ Ω) :
    letI := p.charted
    letI := p.complex ∞
    let W := Lecture.WeilFrames.choose A hdD
    let Lₓ := W.frames.bundle p
    letI := (OnOpen.pure n Ω).charted
    letI := (OnOpen.pure n Ω).complex ∞
    Nonempty (UnitaryFrames (OnOpen.restrictLine Ω Lₓ)) →
    ∃ V : TopologicalSpace.Opens X, Lecture.supportOf A D ⊆ V ∧ IsConnected (V : Set X) ∧
      IsCompact (closure (V : Set X)) ∧ (closure (V : Set X))ᶜ.Nonempty ∧
      LocallyPseudoconvex n V := by
  let := p.charted
  let := p.complex ∞
  let := (OnOpen.pure n Ω).charted
  let := (OnOpen.pure n Ω).complex ∞
  let : LocallyCompactSpace Ω := ChartedSpace.locallyCompactSpace (H n) Ω
  let : LocallyConnectedSpace Ω := ChartedSpace.locallyConnectedSpace (H n) Ω
  intro W Lₓ h
  let cover := OnOpen.restrictCover Ω W.cover
  let e := OnOpen.restrictEquations Ω (W.frames.equations p)
  let Z := Shrink.inside Ω (Lecture.supportOf A D)
  have hz : IsConnected Z := inside_connected Ω hi hy
  obtain ⟨g,hg⟩ := (unitary_iff_flat_metric cover).mp h
  let ρ := fun x : Ω => g.radius cover e x ^ 2
  have hρ : Continuous ρ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨S,ho,hx,a,ha,hl⟩ := unit_equation cover e g hg x
    apply (((ha.continuousOn.continuousAt (ho.mem_nhds hx)).norm).pow 2).congr_of_eventuallyEq
    filter_upwards [ho.eventually_mem hx] with y hy'
    exact (hl y hy').2.symm
  have hzero (x : Ω) : ρ x = 0 ↔ x ∈ Z := by
    obtain ⟨S,_,hx,a,_,hl⟩ := unit_equation cover e g hg x
    rw [show ρ x = _ from (hl x hx).2.symm,sq_eq_zero_iff,norm_eq_zero]
    exact (hl x hx).1
  obtain ⟨w,_,hw⟩ := e.puncture_nonempty cover hz.nonempty isOpen_univ (subset_univ Z)
  obtain ⟨O,hO,hZO,hOc⟩ := exists_isOpen_superset_and_isCompact_closure (Shrink.compact hi hk)
  let U := O ∩ {w}ᶜ
  have hU : IsOpen U := hO.inter isOpen_compl_singleton
  have hZU : Z ⊆ U := fun z hz' => ⟨hZO hz',fun hzw => hw ((show z = w from hzw) ▸ hz')⟩
  have hc : IsCompact (closure U) :=
    hOc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨a,ha,hbound⟩ := Levels.frontier_lower_bound hc hU hZU hρ (fun _ => sq_nonneg _) hzero
  obtain ⟨ε,hε,hlt⟩ := exists_between ha
  obtain ⟨y,hyy⟩ := hz.nonempty
  let B := connectedComponentIn (U ∩ {x | ρ x < ε}) y
  obtain ⟨ho,hcon,hsub,hc',hin,hlevel⟩ :=
    Levels.component_at_level hU hc hz hZU hρ hzero hε
      (fun z hz' => hlt.trans_le (hbound z hz')) hyy
  let V : TopologicalSpace.Opens X := ⟨Subtype.val '' B,Ω.isOpen.isOpenMap_subtypeVal B ho⟩
  have hcl : closure (V : Set X) ⊆ Subtype.val '' closure B :=
    closure_minimal (image_mono subset_closure) (hc'.image continuous_subtypeVal).isClosed
  refine ⟨V,fun x hx => ⟨⟨x,hi hx⟩,hsub hx,rfl⟩,hcon.image _ continuous_subtypeVal.continuousOn,
    (hc'.image continuous_subtypeVal).of_isClosed_subset isClosed_closure hcl,⟨w.val,?_⟩,?_⟩
  · intro hm
    obtain ⟨z,hz',he⟩ := hcl hm
    exact (hin hz').2 (show z = w from Subtype.ext he)
  · refine local_stein_level ho hc' hε
      (fun _ h' => (connectedComponentIn_subset _ _ h').2) (fun _ h' => hlevel h') ?_
    intro x
    obtain ⟨S,hS,hx,f,hf,hl⟩ := unit_equation cover e g hg x
    exact ⟨S,hS,hx,f,hf,fun z h' => (hl z h').2⟩

end DivisorNeighborhoods.Trace
