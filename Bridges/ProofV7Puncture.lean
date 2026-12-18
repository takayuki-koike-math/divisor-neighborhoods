module

public import Bridges.EdgeOpenJet
public import Bridges.LectureGrowth

/-!
# Data intrinsically on the punctured open manifold

The values assigned on the missing divisor play no role. Smoothness,
the disc test, the Hessian rank and convergence are transported using
the actual open-submanifold charts of the lecture notes.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Kahler Filter Set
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


omit [T2Space X] [SecondCountableTopology X] in
theorem rank_restrict (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    SmoothAt (H n) u x.val →
    (complexHessian n (u ∘ Subtype.val) x).rank = (complexHessian n u x.val).rank := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  intro hs
  obtain ⟨hr,_,hl⟩ := Native.open_jet h u x
  rw [hessian_rank (hr.mpr hs),hessian_rank hs]
  unfold complexRank leviMatrix
  rw [hl]

omit [T2Space X] [SecondCountableTopology X] in
theorem map_approach (hY : IsClosed Y) (hU : IsOpen U) (hi : Y ⊆ U) :
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
    let p := (Subtype.val : P → X)
    map p (comap p (𝓝ˢ Y)) = punctured Y := by
  intro P p
  have he : range p = U ∩ Yᶜ := Subtype.range_val
  have hle : 𝓝ˢ Y ≤ 𝓟 U := le_principal_iff.mpr (hU.mem_nhdsSet.mpr hi)
  rw [map_comap,he,← inf_principal,← inf_assoc,inf_eq_left.mpr hle]
  rfl

omit [T2Space X] [SecondCountableTopology X] in
theorem smooth_descend (x : O) :
    letI := h.charted
    letI := (Atlas.open_pure h O).charted
    ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (u ∘ Subtype.val) x →
      ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u x.val := by
  let := h.charted
  let := (Atlas.open_pure h O).charted
  intro hs
  have ht := (Native.open_jet h u x).1.mp (Coordinates.smooth_pull hs)
  rw [contMDiffAt_iff]
  simp only [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
    contDiffWithinAt_univ]
  exact ⟨ht.continuous,ht⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem psh_descend (f : O → ℝ) (hf : u ∘ Subtype.val = f) :
    let g := Atlas.open_pure h O
    letI := h.charted
    letI := g.charted
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f → Plurisubharmonic g f univ →
      (ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (O : Set X) ∧ Plurisubharmonic h u (O : Set X)) ∧
      ∀ x : O, (complexHessian n f x).rank = (complexHessian n u x.val).rank := by
  intro g
  let := h.charted
  let := g.charted
  subst f
  intro hs hp
  have he := (smooth_psh_iff g isOpen_univ).mpr ⟨hs.contMDiffOn,hp⟩
  refine ⟨(smooth_psh_iff h O.isOpen).mp ⟨?_,?_⟩,?_⟩
  · intro x hx
    exact (smooth_descend h (u := u) ⟨x,hx⟩ (hs _)).contMDiffWithinAt
  · intro x hx
    rw [← (Native.open_jet h u (⟨x,hx⟩ : O)).2.2]
    exact he.semipos _ (mem_univ _)
  · intro x
    exact rank_restrict h x (Coordinates.smooth_pull (smooth_descend h (u := u) x (hs x)))

end DivisorNeighborhoods.VersionSeven
