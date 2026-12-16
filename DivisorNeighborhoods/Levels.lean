module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Basic

/-!
# Neighborhoods cut out by small levels (v7, Theorem 1.1, lines 794–806)

Take the ambient space to be the open domain Ω and the radius to be the
squared norm of the canonical section. Sard's theorem supplies arbitrarily
small positive regular values. This file constructs the connected
neighborhoods and controls their frontiers. Smoothness and Levi flatness
require the local geometry of those regular levels.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace DivisorNeighborhoods.Levels

variable {X : Type*} [TopologicalSpace X] {U Y : Set X} {ρ : X → ℝ}

/-- A compact outer boundary disjoint from the zero set admits a positive
lower bound, including the case of empty boundary. -/
theorem frontier_lower_bound (hc : IsCompact (closure U)) (hU : IsOpen U)
    (hY : Y ⊆ U) (hρ : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hz : ∀ x, ρ x = 0 ↔ x ∈ Y) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ frontier U, a ≤ ρ x := by
  have hf := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases h : (frontier U).Nonempty
  · obtain ⟨x, hx, hmin⟩ := hf.exists_isMinOn h hρ.continuousOn
    refine ⟨ρ x, (hn x).lt_of_ne ?_, fun _ hy => hmin hy⟩
    intro he
    have hu := hY ((hz x).mp he.symm)
    exact hx.2 (hU.interior_eq.symm ▸ hu)
  · exact ⟨1, one_pos, fun x hx => (h ⟨x, hx⟩).elim⟩

/-- Local equality with the level, under the two topological facts supplied
by a regular level chart. The portion of the strict sublevel in the chart
is preconnected, and every point of the level there is approached from below.
This justifies passing from the full level to the selected component. -/
theorem frontier_eq_level_in_chart {S W L : Set X} {x y : X}
    (hx : x ∈ frontier (connectedComponentIn S y)) (hW : IsOpen W) (hxW : x ∈ W)
    (hside : IsPreconnected (W ∩ S)) (happroach : W ∩ L ⊆ closure (W ∩ S))
    (hdisj : Disjoint L S) (hlevel : frontier (connectedComponentIn S y) ⊆ L) :
    W ∩ frontier (connectedComponentIn S y) = W ∩ L := by
  obtain ⟨z, hzw, hz⟩ := mem_closure_iff.mp hx.1 W hW hxW
  have hin : W ∩ S ⊆ connectedComponentIn S y := by
    rw [connectedComponentIn_eq hz]
    exact hside.subset_connectedComponentIn ⟨hzw, connectedComponentIn_subset _ _ hz⟩
      inter_subset_right
  refine Subset.antisymm (inter_subset_inter_right W hlevel) ?_
  intro p hp
  refine ⟨hp.1, closure_mono hin (happroach hp), fun hi => ?_⟩
  exact Set.disjoint_left.mp hdisj hp.2 (connectedComponentIn_subset _ _ (interior_subset hi))

variable [LocallyConnectedSpace X]

/-- A frontier point of a component of an open set cannot lie in that set.
The component through such a point would be an open neighborhood meeting
the original component. -/
theorem notMem_of_mem_frontier_component (hU : IsOpen U) {x y : X}
    (hy : y ∈ frontier (connectedComponentIn U x)) : y ∉ U := by
  intro hyU
  have hopen : IsOpen (connectedComponentIn U y) := hU.connectedComponentIn
  obtain ⟨z, hzy, hzx⟩ := mem_closure_iff.mp hy.1 _ hopen (mem_connectedComponentIn hyU)
  apply hy.2
  rw [IsOpen.interior_eq hU.connectedComponentIn, connectedComponentIn_eq hzx,
    ← connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn hyU

/-- The specific component used on lines 799–804. Its closure stays inside
the prescribed open set, and every boundary point lies on the chosen level. -/
theorem component_at_level (hU : IsOpen U) (hc : IsCompact (closure U))
    (hY : IsConnected Y) (hYU : Y ⊆ U) (hρ : Continuous ρ)
    (hz : ∀ x, ρ x = 0 ↔ x ∈ Y) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ frontier U, ε < ρ x) {y : X} (hy : y ∈ Y) :
    let V := connectedComponentIn (U ∩ {x | ρ x < ε}) y
    IsOpen V ∧ IsConnected V ∧ Y ⊆ V ∧ IsCompact (closure V) ∧
      closure V ⊆ U ∧ frontier V ⊆ {x | ρ x = ε} := by
  let S := U ∩ {x | ρ x < ε}
  let V := connectedComponentIn S y
  have hS : IsOpen S := hU.inter (isOpen_lt hρ continuous_const)
  have hYS : Y ⊆ S :=
    fun x hx => ⟨hYU hx, ((hz x).mpr hx).trans_lt hε⟩
  have hVS : V ⊆ S := connectedComponentIn_subset S y
  have hcl : closure V ⊆ closure U := closure_mono (hVS.trans inter_subset_left)
  have hle : closure V ⊆ {x | ρ x ≤ ε} :=
    closure_minimal (fun x hx => le_of_lt (show ρ x < ε from (hVS hx).2))
      (isClosed_le hρ continuous_const)
  have hin : closure V ⊆ U := by
    intro x hx
    by_contra hxU
    exact (hsep x ⟨hcl hx, fun hi => hxU (interior_subset hi)⟩).not_ge (hle hx)
  refine ⟨hS.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr (hYS hy),
    hY.isPreconnected.subset_connectedComponentIn hy hYS,
    hc.of_isClosed_subset isClosed_closure hcl, hin, ?_⟩
  intro x hx
  change ρ x = ε
  exact le_antisymm (hle hx.1) (le_of_not_gt
    (fun hlt => notMem_of_mem_frontier_component hS hx ⟨hin hx.1, hlt⟩))

variable [LocallyCompactSpace X] [T2Space X] {regular : ℝ → Prop}

/-- Given any neighborhood of the zero set, one finds a connected open
neighborhood with compact closure inside it and frontier on one regular level.
The hypothesis on `regular` is the precise density input from Sard's theorem. -/
theorem exists_level_inside (hK : IsCompact Y) (hY : IsConnected Y)
    (hρ : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ Y)
    (hreg : ∀ a : ℝ, 0 < a → ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ regular ε)
    {N : Set X} (hN : N ∈ 𝓝ˢ Y) :
    ∃ (V : Set X) (ε : ℝ), IsOpen V ∧ IsConnected V ∧ Y ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ N ∧ 0 < ε ∧ regular ε ∧
      frontier V ⊆ {x | ρ x = ε} := by
  obtain ⟨O, hO, hYO, hON⟩ := mem_nhdsSet_iff_exists.mp hN
  obtain ⟨W, hW, hYW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hU : IsOpen (O ∩ W) := hO.inter hW
  have hYU : Y ⊆ O ∩ W := subset_inter hYO hYW
  have hc : IsCompact (closure (O ∩ W)) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  obtain ⟨a, ha, hbound⟩ := frontier_lower_bound hc hU hYU hρ hn hz
  obtain ⟨ε, hε, hlt, hregular⟩ := hreg a ha
  obtain ⟨y, hy⟩ := hY.nonempty
  obtain ⟨ho, hcon, hsub, hcompact, hin, hlevel⟩ :=
    component_at_level hU hc hY hYU hρ hz hε (fun x hx => hlt.trans_le (hbound x hx)) hy
  exact ⟨_, ε, ho, hcon, hsub, hcompact, hin.trans (inter_subset_left.trans hON),
    hε, hregular, hlevel⟩

/-- The neighborhood basis assertion of Theorem 1.1 at the topological level.
The predicate `regular` can select any collection of arbitrarily small
positive values. The boundary is a compact subset of a single such level. -/
theorem regular_level_basis (hK : IsCompact Y) (hY : IsConnected Y)
    (hρ : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x) (hz : ∀ x, ρ x = 0 ↔ x ∈ Y)
    (hreg : ∀ a : ℝ, 0 < a → ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ regular ε) :
    (𝓝ˢ Y).HasBasis (fun V : Set X => IsOpen V ∧ IsConnected V ∧ Y ⊆ V ∧
      IsCompact (closure V) ∧ IsCompact (frontier V) ∧
      ∃ ε : ℝ, 0 < ε ∧ regular ε ∧ frontier V ⊆ {x | ρ x = ε}) id := by
  constructor
  intro N
  constructor
  · intro hN
    obtain ⟨V, ε, ho, hcon, hsub, hc, hin, hε, hregular, hlevel⟩ :=
      exists_level_inside hK hY hρ hn hz hreg hN
    exact ⟨V, ⟨ho, hcon, hsub, hc, hc.of_isClosed_subset isClosed_frontier
      frontier_subset_closure, ε, hε, hregular, hlevel⟩, subset_closure.trans hin⟩
  · rintro ⟨V, ⟨ho, _, hsub, _⟩, hin⟩
    exact mem_nhdsSet_iff_exists.mpr ⟨V, ho, hsub, hin⟩

end DivisorNeighborhoods.Levels
