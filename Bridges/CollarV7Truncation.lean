module

public import Bridges.CollarV7Domain
public import Bridges.EdgeLocal

/-!
# A fixed collar for every smooth function

The outer collar can be chosen before the function, as can its inner
edge. Only the threshold of the lower truncation depends on the function.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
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

omit [SecondCountableTopology X] in
include h in
/-- Select a pair of nested neighborhoods before the function. -/
theorem fixed_collar (hY : IsCompact Y) (hU : IsOpen U) (hy : Y ⊆ U) :
    ∃ V T : Set X, IsOpen V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsCompact T ∧ Y ⊆ interior T ∧ T ⊆ V := by
  let := h.charted
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨K,hK,hi,hsub⟩ := exists_compact_between hY hU hy
  obtain ⟨T,hT,ht,ht'⟩ := exists_compact_between hY isOpen_interior hi
  have hh : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
  exact ⟨interior K,T,isOpen_interior,hi,hK.of_isClosed_subset isClosed_closure hh,
    hh.trans hsub,hT,ht,ht'⟩

variable {L T : Set X}

omit [SecondCountableTopology X] in
theorem truncate_collar (hY : IsCompact Y) (hU : IsOpen U)
    (ho : IsOpen L) (hK : IsCompact (closure L)) (hi : closure L ⊆ U)
    (hT : Y ⊆ interior T) (ht : T ⊆ L) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ (U \ Y) →
      ∃ b : ℝ, 0 < b ∧ ∀ c ≥ b, let u := Cutoff.truncate c ∘ Φ
        OuterZero u L Y ∧
        (∀ x ∈ closure L, x ∉ interior T → ∀ᶠ z in 𝓝 x, u z = 0) ∧
        ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (L \ Y) ∧
        (Plurisubharmonic h Φ (U \ Y) → Plurisubharmonic h u (L \ Y)) := by
  let := h.charted
  intro hs
  have hsub : closure L \ interior T ⊆ U \ Y := sdiff_subset_sdiff hi hT
  have hu : L \ Y ⊆ U \ Y := sdiff_subset_sdiff_left (subset_closure.trans hi)
  obtain ⟨B,hB⟩ := (hK.diff isOpen_interior).bddAbove_image (hs.continuousOn.mono hsub)
  refine ⟨max B 0 + 1,by linarith [le_max_right B (0 : ℝ)],?_⟩
  intro c hc u
  have hz (x : X) (hx : x ∈ closure L) (hn : x ∉ interior T) :
      ∀ᶠ z in 𝓝 x, u z = 0 := by
    have he : Φ x ≤ B := hB ⟨x,⟨hx,hn⟩,rfl⟩
    have hlt : Φ x < c := by linarith [le_max_left B (0 : ℝ)]
    have hh := hs.continuousOn.continuousAt ((hU.sdiff hY.isClosed).mem_nhds (hsub ⟨hx,hn⟩))
    exact Cutoff.comp_zero ((hh.eventually (gt_mem_nhds hlt)).mono fun _ h => le_of_lt h)
  refine ⟨?_,hz,(Cutoff.smooth_truncate c).contMDiff.comp_contMDiffOn (hs.mono hu),?_⟩
  · intro x hx
    exact (hz x hx.1 (fun h' => hx.2 (interior_mono ht h'))).filter_mono nhdsWithin_le_nhds
  intro hp
  have hp' : Plurisubharmonic h Φ (L \ Y) :=
    fun hD γ hd' hγ => hp hD γ hd' (hγ.mono_right hu)
  have e := smooth_psh_iff (u := Φ) h (ho.sdiff hY.isClosed)
  intro W hW
  exact ((smooth_psh_iff h (ho.sdiff hY.isClosed)).mp
    (truncate_psh hY ho (e.mpr ⟨hs.mono hu,hp'⟩) c)).2 hW

omit [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] in
theorem truncate_upper {s : Filter X} {ρ : X → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hρ : ∀ x, 0 ≤ ρ x)
    (hg : ∀ᶠ x in s, Φ x ≤ B * ρ x ^ (-β)) :
    ∀ᶠ x in s, 0 ≤ (Cutoff.truncate c ∘ Φ) x ∧
      (Cutoff.truncate c ∘ Φ) x ≤ B * ρ x ^ (-β) := by
  filter_upwards [hg] with x hx
  refine ⟨Cutoff.truncate_nonneg _ _,?_⟩
  rw [Function.comp_apply]
  by_cases he : c ≤ Φ x
  · exact (Cutoff.truncate_le_sub he).trans ((sub_le_self _ hc).trans hx)
  rw [Cutoff.truncate_zero (le_of_not_ge he)]
  exact mul_nonneg hB (Real.rpow_nonneg (hρ x) _)

end DivisorNeighborhoods.Lecture
