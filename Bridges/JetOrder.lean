module

public import Bridges.Assembly

/-!
# First obstruction for the actual Ueda jet sheaf

The order-zero generator extends to itself. Restriction of a unit jet
gives a unit jet with the same reduction. Existence at all orders is
quantified separately at each order as in the introduction of v7.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Assembly
open Ueda Flat.CenterGenerator Set
open scoped Topology Manifold ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {E M J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    {τ : Flat.CenterGenerator Y L} {j k : ℕ}

def Extension.zero (τ : Flat.CenterGenerator Y L) : Extension τ 0 where
  coeff := τ.coeff
  unit := τ.coeff_isUnit
  reduces i := Formal.truncate_refl Y 0 _ _
  overlaps i s p hi hs := by
    let x : ↥(chart Y L i ⊓ chart Y L s) := ⟨p,hi,hs⟩
    exact congrArg (fun a => a.val x) (τ.overlap i s)

def Extension.truncate (T : Extension τ k) (h : j ≤ k) : Extension τ j where
  coeff i := Formal.truncate Y h _ (T.coeff i)
  unit i := (T.unit i).map _
  reduces i := (Formal.truncate_comp Y (Nat.zero_le _) h _ _).trans (T.reduces i)
  overlaps i s x hi hs := by
    have he := congrArg (Formal.pointTruncate Y h x) (T.overlaps i s x hi hs)
    rw [map_mul,Formal.pointTruncate_mk] at he
    exact he

theorem Extension.failure_mono (h : j ≤ k) (hf : IsEmpty (Extension τ j)) :
    IsEmpty (Extension τ k) := ⟨fun T => hf.false (T.truncate h)⟩

def InfiniteType (τ : Flat.CenterGenerator Y L) := ∀ k : ℕ, Nonempty (Extension τ k)

theorem infiniteType_iff : InfiniteType τ ↔ ∀ k : ℕ, 1 ≤ k → Nonempty (Extension τ k) := by
  refine ⟨fun h k _ => h k,?_⟩
  rintro h (_|k)
  · exact ⟨Extension.zero τ⟩
  · exact h _ (Nat.succ_pos k)

open Classical in
def obstructionOrder (τ : Flat.CenterGenerator Y L) : ℝ≥0∞ :=
  if h : ∃ k, IsEmpty (Extension τ k) then Nat.find h else ⊤

theorem obstructionOrder_eq_top : obstructionOrder τ = ⊤ ↔ InfiniteType τ := by
  classical
  unfold obstructionOrder
  split
  · rename_i h
    exact ⟨fun he => (ENNReal.natCast_ne_top _ he).elim,fun hh =>
      (hh _).elim fun T => ((Nat.find_spec h).false T).elim⟩
  · rename_i h
    exact ⟨fun _ k => not_isEmpty_iff.mp (fun hk => h ⟨k,hk⟩),fun _ => rfl⟩

/-- A lift exists exactly below the first failure. -/
theorem extension_iff_lt :
    Nonempty (Extension τ k) ↔ (k : ℝ≥0∞) < obstructionOrder τ := by
  classical
  unfold obstructionOrder
  split
  · rename_i h
    rw [Nat.cast_lt]
    exact ⟨fun ⟨T⟩ => lt_of_not_ge fun he => (Nat.find_spec h).false (T.truncate he),
      fun hk => not_isEmpty_iff.mp (Nat.find_min h hk)⟩
  · rename_i h
    exact ⟨fun _ => ENNReal.natCast_lt_top _,fun _ => not_isEmpty_iff.mp (fun hk => h ⟨k,hk⟩)⟩

theorem failed_iff_le : IsEmpty (Extension τ k) ↔ obstructionOrder τ ≤ (k : ℝ≥0∞) := by
  rw [← not_lt,← extension_iff_lt,not_nonempty_iff]

theorem order_positive (τ : Flat.CenterGenerator Y L) : 0 < obstructionOrder τ := by
  simpa using (extension_iff_lt.mp (Nonempty.intro (Extension.zero τ)))

end DivisorNeighborhoods.Assembly
