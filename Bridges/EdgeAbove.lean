module

public import Bridges.EdgeTail

/-!
# Rank on high superlevel sets

Only the part on which the convex cutoff is affine is used to deduce
a pointwise bound for the original function. Neither exhaustion nor
growth from below enters this argument.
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


/-- For one order of (4.5), every sufficiently high point in V has
rank at most one and is Levi-flat when regular. The constants V and C work for all orders
satisfying the indicated inequalities. -/
theorem rank_above (hne : D ≠ 0) (hn : 2 ≤ n)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) → Plurisubharmonic h Φ (U \ Y) →
    ∃ (V : Set X) (C : ℝ), IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∩ O ∧
      ∀ (m₀ m : (line A D).data.Metric) (μ : ℕ) (β : ℝ),
        smallOn h hd w.metric m₀ m μ → 0 ≤ β → WeilPower A D Φ β → β + 1 ≤ (μ : ℝ) →
          ∀ x ∈ V \ Y, C < Φ x → (complexHessian n Φ x).rank ≤ 1 ∧ RegularFlat (H n) Φ x := by
  let := h.charted
  intro Y hs hp
  obtain ⟨_,V,ho,hi,hc,hsub,hall⟩ := localForms_near h hd hne hn hO w hw hY hU hy hs
  obtain ⟨t,ht⟩ := eventually_atTop.1 hall
  refine ⟨V,t+1,ho,hi,hc,hsub,?_⟩
  intro m₀ m μ β he hb hβ hμ x hx hx'
  have hxU : x ∈ U \ Y := ⟨(hsub (subset_closure hx.1)).1,hx.2⟩
  have hu' := (smooth_psh_iff h (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have hreg := hu'.at_point (hU.sdiff hY.isClosed) hxU
  rw [hessian_rank hreg,hreg.complexRank_eq]
  apply hreg.high (hu'.semipos _ hxU) _ hx'
  intro c hc'
  obtain ⟨_,_,hu,d,hp',hg⟩ := ht c hc'
  have hm := ChernDataOn.mass h hd hne hn hw hi hc (hsub.trans inter_subset_right)
    d he hu (hp' hp) hb (.of_forall fun _ => Cutoff.truncate_nonneg _ _) (hg β hβ) hμ
  have hr := rank_of_mass h hY.isClosed ho (subset_closure.trans (hsub.trans inter_subset_right))
    hm hu x hx
  have hc'' := hreg.comp (Cutoff.smooth_truncate c)
  rwa [hessian_rank hc'',hc''.complexRank_eq] at hr

include hd in
/-- Directly from the single Picard group condition, with a common
neighborhood and threshold chosen before the order or exponent. -/
theorem rank_above_of_class (hne : D ≠ 0) (hn : 2 ≤ n)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hy : supportOf A D ⊆ U) :
    letI := h.charted
    let Y := supportOf A D
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) → Plurisubharmonic h Φ (U \ Y) →
    ∃ (V : Set X) (C : ℝ), IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      ∀ (μ : ℕ) (β : ℝ), 0 ≤ β → WeilPower A D Φ β → β + 1 ≤ (μ : ℝ) →
        let k := Ideals.orderFor (mMax D hY) μ
        Line.classOn A D k ∈ Line.unitaryClasses h (supportAnalytic A D) k →
        ∀ x ∈ V \ Y, C < Φ x → (complexHessian n Φ x).rank ≤ 1 ∧ RegularFlat (H n) Φ x := by
  let := h.charted
  intro Y hs hp
  obtain ⟨O,hO,w,hw⟩ := hk
  obtain ⟨V,C,ho,hi,hc,hsub,hr⟩ := rank_above h hd hne hn hO w hw hY hU hy hs hp
  refine ⟨V,C,ho,hi,hc,hsub.trans inter_subset_left,?_⟩
  intro μ β hb hg hμ k hmem
  have hm : 0 < μ := by exact_mod_cast (show (0:ℝ) < (μ:ℝ) by linarith)
  obtain ⟨⟨m₀⟩,hex⟩ := lemma_4_1_chern h hd hne hY hm hO w.metric hmem
  obtain ⟨m,he⟩ := hex m₀
  exact hr m₀ m μ β he.2.1 hb hg hμ

end DivisorNeighborhoods.VersionSeven
