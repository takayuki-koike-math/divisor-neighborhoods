module

public import Bridges.Normalized.SuspensionType

/-!
# The smooth base of the normal bundle in Lemma 3.1

Transport the complex charts of the square elliptic curve by the section.
In these charts both the retraction onto the curve and the inclusion are
holomorphic. The identity on the curve is the one from the suspension.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Tube
open ANNS.ChapterIII ComplexTangent ComplexGeometry Projection Set Filter
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

private theorem regular {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {D : Atlas Y} {m n : ℕ} (a : A.Pure m) (b : D.Pure n)
    {f : X → Y} (hf : A.Regular D f) :
    letI := a.charted
    letI := b.charted
    ContMDiff 𝓘(ℂ,H m) 𝓘(ℂ,H n) ∞ f := by
  let := a.charted
  let := b.charted
  intro x
  have h := (Atlas.regularAt_iff (b.admitted (f x)) (b.mem (f x))).mp (hf x)
  have hd : AnalyticAt ℂ (b.coord (f x) ∘ f ∘ (a.coord x).symm) (a.coord x x) :=
    (analyticAt_pi_iff (f := fun i z => b.coord (f x) (f ((a.coord x).symm z)) i)).mpr
      fun i => (Atlas.good_iff (a.admitted x) (a.mem x)).mp (h.2 i)
  exact contMDiffAt_iff.mpr ⟨h.1,hd.contDiffAt.contDiffWithinAt⟩

private theorem transport {Y : Type} [TopologicalSpace Y] (g : Square ≃ₜ Y) :
    letI := square_pure.charted
    ∃ (_ : ChartedSpace ℂ Y) (_ : IsManifold 𝓘(ℂ) ∞ Y),
      ContMDiff 𝓘(ℂ,H 1) 𝓘(ℂ) ∞ g ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ,H 1) ∞ g.symm := by
  let := square_pure.charted
  let := square_pure.complex ∞
  let e : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let c := fun x : Square => (chartAt (H 1) x).transHomeomorph e.toHomeomorph
  let d := fun y : Y => g.symm.transOpenPartialHomeomorph (c (g.symm y))
  let : ChartedSpace ℂ Y := {
    atlas := range d
    chartAt := d
    mem_chart_source := fun y => mem_chart_source (H 1) (g.symm y)
    chart_mem_atlas := fun _ => mem_range_self _ }
  have hf (x : Square) : ContMDiffOn 𝓘(ℂ,H 1) 𝓘(ℂ) ∞ (c x) (c x).source :=
    e.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have hi (x : Square) : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,H 1) ∞ (c x).symm (c x).target :=
    contMDiffOn_chart_symm.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ h => h)
  have hm : IsManifold 𝓘(ℂ) ∞ Y := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩ z hz
    have hz₁ : z ∈ (c (g.symm u)).target := hz.1.1
    have hz₂ : g.symm (g ((c (g.symm u)).symm z)) ∈ (c (g.symm v)).source := hz.1.2
    rw [g.symm_apply_apply] at hz₂
    have hl := (hf (g.symm v)).contMDiffAt ((c (g.symm v)).open_source.mem_nhds hz₂)
    have hr := (hi (g.symm u)).contMDiffAt ((c (g.symm u)).open_target.mem_nhds hz₁)
    apply ContDiffAt.contDiffWithinAt
    apply (hl.comp z hr).contDiffAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun w => congrArg (c (g.symm v))
      (g.symm_apply_apply ((c (g.symm u)).symm w))
  refine ⟨inferInstance,hm,?_,?_⟩
  · intro x
    refine contMDiffAt_iff.mpr ⟨g.continuous.continuousAt,?_⟩
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiff.contDiffAt.congr_of_eventuallyEq
    let a := chartAt (H 1) x
    filter_upwards [a.open_target.mem_nhds (a.map_source (mem_chart_source (H 1) x))] with z hz
    change c (g.symm (g x)) (g.symm (g (a.symm z))) = e z
    rw [g.symm_apply_apply,g.symm_apply_apply]
    exact congrArg e (a.right_inv hz)
  · intro y
    refine contMDiffAt_iff.mpr ⟨g.symm.continuous.continuousAt,?_⟩
    apply ContDiffAt.contDiffWithinAt
    apply e.symm.contDiff.contDiffAt.congr_of_eventuallyEq
    let a := chartAt (H 1) (g.symm y)
    filter_upwards [(d y).open_target.mem_nhds ((d y).map_source (mem_chart_source ℂ y))]
      with z hz
    change a (g.symm (g (a.symm (e.symm z)))) = e.symm z
    rw [g.symm_apply_apply]
    exact a.right_inv hz

/-- Give the curve the complex structure of the square elliptic curve. -/
theorem base {X : Type} [TopologicalSpace X] {A : Atlas X}
    (k : A.Pure 2) {C : Set X} (h : SquareRetraction A C) :
    letI := k.charted
    ∃ (_ : ChartedSpace ℂ C) (_ : IsManifold 𝓘(ℂ) ∞ C) (r : X → C),
      ContMDiff 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ r ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ,H 2) ∞ (Subtype.val : C → X) ∧ ∀ q : C, r q.val = q := by
  let := k.charted
  let := square_pure.charted
  obtain ⟨p,s,hp,hs,hl,rfl⟩ := h
  let g := hs.toEmbedding.embedding.toHomeomorph
  obtain ⟨cs,hm,hg,hi⟩ := transport g
  refine ⟨cs,hm,g ∘ p,hg.comp (regular k square_pure hp),?_,?_⟩
  · have he : (Subtype.val : range s → X) = s ∘ g.symm := by
      funext y
      exact congrArg Subtype.val (g.apply_symm_apply y).symm
    rw [he]
    exact (regular square_pure k hs.toEmbedding.immersion.regular).comp hi
  · rintro ⟨_,x,rfl⟩
    exact Subtype.ext (congrArg s (hl x))

end DivisorNeighborhoods.Gamma.Tube
