module

public import Bridges.ProofV7Puncture

/-!
# Theorem 1.3 (1) with Φ defined only on the complement

The source of Φ is the open complement P in L. Both its Hessian and
the disc condition are computed on P, and convergence to the missing
divisor is tested by the comap of its neighborhood filter.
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


variable {L : Set O}

/-- A function on the punctured domain suffices, with no extension data. -/
theorem theorem_1_3_1_punctured (hne : D ≠ 0)
    (hO : supportOf A D ⊆ O) (w : Fundamental.PositiveForm (Atlas.open_pure h O)) (hw : w.Kahler)
    (hY : IsCompact (supportOf A D)) (hL : IsOpen L) (hi : Shrink.inside O (supportOf A D) ⊆ L) :
    let Y := Shrink.inside O (supportOf A D)
    let P : TopologicalSpace.Opens O := ⟨L \ Y,hL.sdiff (Shrink.compact hO hY).isClosed⟩
    let g := Atlas.open_pure (Atlas.open_pure h O) P
    letI := g.charted
    let near := comap (Subtype.val : P → O) (𝓝ˢ Y)
    ∀ f : P → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f → Plurisubharmonic g f univ →
      Tendsto f near atTop → 0 < β →
      ∀ m₀ : (lineOver A D O).data.Metric,
        (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in near, f x ≤ B * radiusOver O hd m₀ x.val ^ (-β)) →
        (∀ x, 2 ≤ (complexHessian n f x).rank) →
        FailureOrders h hd hY (2 * endpointExponent β) := by
  intro Y P g
  let := g.charted
  intro near f hs hp ht hb m₀ hg hr
  let a := Atlas.open_pure h O
  let := a.charted
  let p := (Subtype.val : P → O)
  let u := Function.extend p f (fun _ => 0)
  have hu : u ∘ p = f := Function.extend_comp Subtype.val_injective _ _
  have hm : map p near = punctured Y := map_approach (Shrink.compact hO hY).isClosed hL hi
  obtain ⟨⟨hs',hp'⟩,hr'⟩ := psh_descend a (u := u) f hu hs hp
  apply theorem_1_3_1_neighborhood h hd hne hO w hw hY hL hi hs' hp' _ hb m₀
  · obtain ⟨B,hB,hg'⟩ := hg
    refine ⟨B,hB,?_⟩
    rw [← hm,eventually_map]
    exact hg'.mono fun x hx => (congrFun hu x).trans_le hx
  · intro x hx
    exact (hr ⟨x,hx⟩).trans_eq (hr' ⟨x,hx⟩)
  · rwa [← hm,tendsto_map'_iff,hu]

end DivisorNeighborhoods.VersionSeven
