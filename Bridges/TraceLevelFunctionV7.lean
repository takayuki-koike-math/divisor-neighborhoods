module

public import Bridges.TraceExhaustionV7
public import Bridges.PrimitiveV7Cutoff

/-!
# The defining function in the boundary charts of Lemma 2.3

Extend the exhaustion smoothly across the complement of U without
changing its germ anywhere on the closed sublevel.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Exterior Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000

variable {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ} [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X] {U : Set X}
    (P : SteinPotential n U) (l : ℕ)

theorem exists_capped :
    ∃ f : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f ∧
      (∀ x ∈ U ∩ {z | P.ρ z ≤ P.levels l}, f =ᶠ[𝓝 x] P.ρ) ∧
      ∀ x ∉ U ∩ {z | P.ρ z ≤ P.levels l}, P.levels l < f x := by
  obtain ⟨χ,hχ,_,hs,hone,hb⟩ :=
    Primitive.cutoff_inside (E := H n) (P.compact (P.levels l)) P.opened inter_subset_left
  let t := P.levels l
  let f := fun x => χ x * P.ρ x + (1 - χ x) * (t+1)
  have he (x : X) (hx : χ x = 0) : f x = t+1 := by simp [f,hx]
  refine ⟨f,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have hr := P.smooth.contMDiffAt (P.opened.mem_nhds (hs hx))
      exact ((hχ x).mul hr).add
        (((contMDiffAt_const (c := (1 : ℝ))).sub (hχ x)).mul contMDiffAt_const)
    · apply (contMDiffAt_const (c := t+1)).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      exact he z hz
  · intro x hx
    filter_upwards [hone x hx] with z hz
    simp [f,hz]
  · intro x hx
    by_cases h : χ x = 0
    · rw [he x h]
      exact lt_add_one t
    have hU := hs (subset_tsupport χ h)
    have hρ : t < P.ρ x := lt_of_not_ge (fun hy => hx ⟨hU,hy⟩)
    have hp := mul_pos (lt_of_le_of_ne (hb x).1 (Ne.symm h)) (sub_pos.mpr hρ)
    change t < χ x * P.ρ x + (1 - χ x) * (t+1)
    linarith [(hb x).2]

def capped : X → ℝ := (exists_capped P l).choose

theorem capped_smooth : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (capped P l) :=
  (exists_capped P l).choose_spec.1

theorem capped_continuous : Continuous (capped P l) := (capped_smooth P l).continuous

theorem capped_agrees {x : X} (hx : x ∈ U ∩ {z | P.ρ z ≤ P.levels l}) :
    capped P l =ᶠ[𝓝 x] P.ρ := (exists_capped P l).choose_spec.2.1 x hx

theorem capped_le (x : X) : capped P l x ≤ P.levels l ↔ x ∈ U ∩ {z | P.ρ z ≤ P.levels l} := by
  refine ⟨fun h => by_contra fun hn => (not_lt_of_ge h) ((exists_capped P l).choose_spec.2.2 x hn),
    fun h => ?_⟩
  rw [(capped_agrees P l h).self_of_nhds]
  exact h.2

theorem capped_strict : {x | capped P l x < P.levels l} = P.sublevel l := by
  ext x
  constructor
  · intro hx
    have h := (capped_le P l x).mp (le_of_lt hx)
    refine ⟨h.1,?_⟩
    change P.ρ x < P.levels l
    rw [← (capped_agrees P l h).self_of_nhds]
    exact hx
  · intro hx
    change capped P l x < P.levels l
    rw [(capped_agrees P l ⟨hx.1,(show P.ρ x < P.levels l from hx.2).le⟩).self_of_nhds]
    exact hx.2

theorem capped_compact : IsCompact {x | capped P l x ≤ P.levels l} := by
  rw [show {x | capped P l x ≤ P.levels l} = U ∩ {z | P.ρ z ≤ P.levels l}
    from Set.ext (capped_le P l)]
  exact P.compact _

theorem capped_frontier {x : X} (hx : capped P l x = P.levels l) :
    x ∈ frontier (P.sublevel l) := by
  have h := (capped_le P l x).mp hx.le
  rw [P.frontier_eq]
  exact ⟨h.1,(capped_agrees P l h).self_of_nhds.symm.trans hx⟩

theorem capped_diff {x : X} (hx : x ∈ frontier (P.sublevel l)) :
    diff (H n) (capped P l) x = diff (H n) P.ρ x := by
  have he := capped_agrees P l (P.closed_sublevel l hx.1)
  exact (show localFn (H n) (capped P l) x =ᶠ[𝓝 (chartAt (H n) x x)]
    localFn (H n) P.ρ x from Coordinates.pull_eventually (H n) x he).fderiv_eq

theorem capped_regular (x : X) (hx : capped P l x = P.levels l) :
    diff (H n) (capped P l) x ≠ 0 := by
  have h := capped_frontier P l hx
  rw [capped_diff P l h]
  exact (P.frontier_regular h).2.2

theorem capped_normal (x : frontier (P.sublevel l)) :
    differential (E := H n) (id : X → X) (capped P l) x.val = P.normal l x := by
  change put (first (diff (H n) (capped P l) x.val)) = _
  rw [capped_diff P l x.property]
  unfold SteinPotential.normal SteinPotential.defining
  rw [fderiv_sub_const]
  rfl

end DivisorNeighborhoods.Trace.Tensor
