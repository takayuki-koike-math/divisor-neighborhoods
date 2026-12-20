module

public import Bridges.Normalized.HedgehogOrbit
public import Bridges.Normalized.Invariance

/-!
# The dynamical input to Koike–Ogawa §5 for the quadratic germ
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600


/-- External one-variable results, restricted to the germ in v7.
Koike–Ogawa 1.4(i),(iii),(iv) give the invariant compact set and
a dense two-sided orbit. The recurrence used in §5 is the additional
input cited there as Pérez-Marco [P3, Corollaire 1]. -/
def PerezMarco (z : Circle) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Metric.ball 0 ε ∧
    (∃ y ∈ K, y ≠ 0) ∧ holonomy z '' K = K ∧ 0 ∈ frontier K ∧
    (∃ u : ℤ → ℂ, (∀ j, u j ∈ frontier K) ∧
      (∀ j, holonomy z (u j) = u (j + 1)) ∧ frontier K ⊆ closure (range u)) ∧
    ∀ x ∈ frontier K, ∀ V ∈ 𝓝 x, ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ (holonomy z)^[n] x ∈ V

/-- In particular negative iterates are in the closure of the forward
orbit. A return after at least `|j|` steps suffices at index `j`. -/
theorem forward_dense {z : Circle} {K : Set ℂ} {u : ℤ → ℂ}
    (hu : ∀ j, u j ∈ frontier K)
    (hs : ∀ j, holonomy z (u j) = u (j + 1))
    (hd : frontier K ⊆ closure (range u))
    (hr : ∀ x ∈ frontier K, ∀ V ∈ 𝓝 x, ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ (holonomy z)^[n] x ∈ V) :
    frontier K ⊆ closure (range (fun n : ℕ => (holonomy z)^[n] (u 0))) := by
  have step (j : ℤ) (n : ℕ) : (holonomy z)^[n] (u j) = u (j + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,hs]; simp [add_assoc]
  apply hd.trans
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨j,rfl⟩
  refine mem_closure_iff_nhds.mpr ?_
  intro V hV
  obtain ⟨n,hn,h⟩ := hr _ (hu j) V hV j.natAbs
  refine ⟨_,h,(j + n).toNat,?_⟩
  change (holonomy z)^[(_ : ℕ)] (u 0) = (holonomy z)^[n] (u j)
  rw [step,step,zero_add,Int.toNat_of_nonneg (by omega)]

/-- Restrict to a disk where the ANNS representative is univalent.
No separate boundary invariance or nonzero starting point is assumed. -/
theorem PerezMarco.forward {z : Circle} (h : PerezMarco z) : HedgehogInput z := by
  intro ε hε
  let S := MarkedFiber.model z
  have hz : (0 : ℂ) ∈ S.f.source := S.zero.2
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (S.f.open_source.mem_nhds hz)
  obtain ⟨K,hK,hB,hne,hi,h0,⟨u,hu,hstep,hd⟩,hrc⟩ := h (min ε r) (lt_min hε hr)
  have hu' := forward_dense hu hstep hd hrc
  have hs' := hB.trans ((Metric.ball_subset_ball (min_le_right ε r)).trans hs)
  refine ⟨K,hK,hB.trans (Metric.ball_subset_ball (min_le_left _ _)),hi,
    invariant_boundary hK hs' hi,h0,u 0,hu 0,?_,hu'⟩
  intro he
  obtain ⟨y,hy,hy0⟩ := nonzero_boundary hK hne
  have hy' := hu' hy
  refine hy0 (closure_minimal (t := {(0 : ℂ)}) ?_ isClosed_singleton hy')
  rintro _ ⟨n,rfl⟩
  change (holonomy z)^[n] (u 0) = 0
  rw [he]
  exact Function.iterate_fixed (holonomy_zero z) n

end DivisorNeighborhoods.Gamma.Family.Tubes
