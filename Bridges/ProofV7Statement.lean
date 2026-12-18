module

public import Bridges.OpenCriterion
public import Bridges.ProofV7Puncture

/-!
# Theorem 1.3 (1) of version 7

The comparison line on each Y_m, the flat extension and the section τ₀
are fixed. The potential is defined on U minus Y. Assuming that all
positive orders admit lifts, Lemmas 4.1 and 4.2 give rank at most one
near Y, contradicting the rank hypothesis.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Kahler Assembly Filter Set Ueda CategoryTheory
open Lecture.Line (supportAnalytic)
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure n)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D) {U : Set X} {Φ : X → ℝ} {β : ℝ}

/-- The positive-order lifts in the negation of the conclusion also
give the order-zero condition by restriction from Y₁. -/
theorem infinite_of_positive
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0))
    (hτ : Line.Generates τ₀)
    (he : ∀ k : ℕ, 1 ≤ k → ∃ τ : Line.H0 (Line.comparisonModule h hd ho hc b k),
      Line.Generates τ ∧ restrictComparison h hd ho hc b k τ = τ₀) :
    InfiniteComparison h hd ho hc b τ₀ := by
  intro k
  cases k with
  | zero =>
    obtain ⟨s,_,hs'⟩ := he 1 le_rfl
    refine ⟨restrictComparison h hd ho hc b 1 s,?_,?_⟩
    · rw [hs']; exact hτ
    · exact (Line.Frames.down_comp (hy := supportAnalytic A D)
        (hc := (Line.divisorCommon h hd ho hc b).covers) (Nat.zero_le 0) (Nat.zero_le 1) s).trans hs'
  | succ k => exact he _ (Nat.succ_pos k)

/-- Theorem 1.3 (1). A generating lift of τ₀ fails at some positive order. -/
theorem theorem_1_3_1_v7 (hn : 2 ≤ n) (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hU : IsOpen U) (hu : supportOf A D ⊆ U)
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    let Y := supportOf A D
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY.isClosed⟩
    let g := Atlas.open_pure h P
    letI := h.charted
    letI := g.charted
    let F := WeilFrames.choose A hd
    let near := comap (Subtype.val : P → X) (𝓝ˢ Y)
    ∀ (H₀ : Reference (F.frames.bundle h)) (Φ : P → ℝ),
      ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ → Plurisubharmonic g Φ univ →
      Tendsto Φ near atTop → (∀ x, 2 ≤ (complexHessian n Φ x).rank) → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in near,
        Φ x ≤ B * H₀.radius F.cover (F.frames.equations h) x.val ^ (-β)) →
      ∃ m : ℕ, 1 ≤ m ∧
        ¬ ∃ τ : Line.H0 (Line.comparisonModule h hd ho hc b m),
          Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = τ₀ := by
  intro Y P g
  let := h.charted
  let := h.complex ∞
  let := g.charted
  intro F near H₀ Φ hs hp ht hr hb hg
  by_contra he
  have hi := infinite_of_positive h hd ho hc b τ₀ hτ
    (fun k hk' => Classical.byContradiction fun hh => he ⟨k,hk',hh⟩)
  let p := (Subtype.val : P → X)
  let f := Function.extend p Φ (fun _ => 0)
  have hf : f ∘ p = Φ := Function.extend_comp Subtype.val_injective _ _
  have hm : map p near = punctured Y := map_approach hY.isClosed hU hu
  obtain ⟨⟨hs',hp'⟩,hr'⟩ := psh_descend h (u := f) Φ hf hs hp
  have ht' : Tendsto f (punctured Y) atTop := by rwa [← hm,tendsto_map'_iff,hf]
  obtain ⟨B,hB,hg'⟩ := hg
  have hbound : ∀ᶠ x in punctured Y, f x ≤ B * H₀.radius F.cover (F.frames.equations h) x ^ (-β) := by
    rw [← hm,eventually_map]
    exact hg'.mono fun x hx => (congrFun hf x).trans_le hx
  obtain ⟨V,hv,hy,_,hsub,hrank,_⟩ :=
    rank_and_levels h hd hn hne hk hY hcY hU hu ho hc b τ₀ hτ hi H₀ hs' hp' ht' hb ⟨B,hB,hbound⟩
  obtain ⟨x,hx⟩ := (F.frames.equations h).puncture_nonempty F.cover hcY.nonempty hv hy
  let z : P := ⟨x,hsub (subset_closure hx.1),hx.2⟩
  exact (hrank x hx).not_gt ((hr z).trans_eq (hr' z))

end DivisorNeighborhoods.VersionSeven
