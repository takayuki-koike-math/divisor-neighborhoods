module

public import Bridges.ProofV7Failure

/-!
# Three independently chosen neighborhoods

One open set carries the Kähler form, another is the base of the punctured
domain, and a third one carries the reference metric. All comparisons in
Picard groups are still made on the original infinitesimal neighborhoods
of the analytic set.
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


/-- The local analytic hypotheses transferred to the Kähler neighborhood. -/
def LocalTest (O : TopologicalSpace.Opens X) (β : ℝ)
    (f : O → ℝ) (m₀ : (lineOver A D O).data.Metric) (U : Set X) : Prop :=
  let g := Atlas.open_pure h O
  letI := g.charted
  let Y := Shrink.inside O (supportOf A D)
  let L := Shrink.inside O U
  ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f (L \ Y) ∧ Plurisubharmonic g f (L \ Y) ∧
    Tendsto f (punctured Y) atTop ∧
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured Y, f x ≤ B * radiusOver O hd m₀ x ^ (-β)) ∧
    ∀ x ∈ L \ Y, 2 ≤ (complexHessian n f x).rank

theorem local_test (hO : supportOf A D ⊆ O)
    (hY : IsCompact (supportOf A D)) (hU : IsOpen U) (hi : supportOf A D ⊆ U) :
    let Y := supportOf A D
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY.isClosed⟩
    let g := Atlas.open_pure h P
    letI := g.charted
    let near := comap (Subtype.val : P → X) (𝓝ˢ Y)
    ∀ f : P → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f → Plurisubharmonic g f univ →
      Tendsto f near atTop → (∀ x, 2 ≤ (complexHessian n f x).rank) →
      ∀ R : TopologicalSpace.Opens X, Y ⊆ R → ∀ r : (lineOver A D R).data.Metric,
        (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in near, ∀ hx : x.val ∈ R,
          f x ≤ B * radiusOver R hd r ⟨x.val,hx⟩ ^ (-β)) →
        ∀ m₀ : (lineOver A D O).data.Metric, ∃ u : X → ℝ,
          u ∘ (Subtype.val : P → X) = f ∧ LocalTest h hd O β (u ∘ Subtype.val) m₀ U := by
  intro Y P g
  let := h.charted
  let := g.charted
  let := (Atlas.open_pure h O).charted
  intro near f hs hp ht hr R hR r hg m₀
  let p := (Subtype.val : P → X)
  let u := Function.extend p f (fun _ => 0)
  have hu : u ∘ p = f := Function.extend_comp Subtype.val_injective _ _
  have hm : map p near = punctured Y := map_approach hY.isClosed hU hi
  obtain ⟨⟨hs',hp'⟩,hr'⟩ := psh_descend h (u := u) f hu hs hp
  obtain ⟨hs'',hp''⟩ := psh_to_open (O := O) h P.isOpen hs' hp'
  refine ⟨u,hu,hs'',hp'',?_,?_,?_⟩
  · rw [← tendsto_map'_iff,Shrink.map_punctured hO]
    change Tendsto u (punctured Y) atTop
    rwa [← hm,tendsto_map'_iff,hu]
  · apply (power_over h O hd m₀ hY hO).mp
    apply (power_over h R hd r hY hR).mpr
    obtain ⟨B,hB,hg'⟩ := hg
    have hb : ∀ᶠ x in punctured Y, ∀ hx : x ∈ R,
        u x ≤ B * radiusOver R hd r ⟨x,hx⟩ ^ (-β) := by
      rw [← hm,eventually_map]
      exact hg'.mono fun x hx hx' => (congrFun hu x).trans_le (hx hx')
    rw [← Shrink.map_punctured hR,eventually_map] at hb
    exact ⟨B,hB,hb.mono fun x hx => hx x.property⟩
  intro x hx
  have hf : SmoothAt (H n) u x.val := Coordinates.smooth_pull
    (hs'.contMDiffAt (P.isOpen.mem_nhds hx))
  rw [rank_restrict h x hf]
  exact (hr ⟨x.val,hx⟩).trans_eq (hr' ⟨x.val,hx⟩)

end DivisorNeighborhoods.VersionSeven
