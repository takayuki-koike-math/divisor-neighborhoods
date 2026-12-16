module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected high levels in a normal collar (v7, Lemma 3.1, lines 909–925)

In normal coordinates for the Morse–Bott minimum of `Φ^(-1/ℓ)`, the function
`Φ` has the radial expression `1 / r^(2ℓ)`. The geometric input below is a
parametrization of the punctured collar with this expression. The proof
derives connectedness from the circle fibers over a connected base, finds the
unique radius for a high level, and rules out components outside the collar.
It does not require a global trivialization of the circle bundle.
-/

@[expose] public section

open Set Filter

namespace DivisorNeighborhoods.Collar

variable {B S X : Type*} [TopologicalSpace B] [TopologicalSpace S] [TopologicalSpace X]

/-- For a continuous open surjection with connected fibers, connectedness
of the base implies connectedness of the total space. -/
theorem connected_of_connected_fibers [ConnectedSpace B] (p : S → B)
    (hc : Continuous p) (ho : IsOpenMap p) (hs : Function.Surjective p)
    (hf : ∀ b : B, IsConnected (p ⁻¹' {b})) : ConnectedSpace S := by
  have hq := (ho.isQuotientMap hc hs).isCoinducing
  apply connectedSpace_iff_univ.mpr
  simpa only [preimage_univ] using
    hq.isConnected_preimage_of_isClosed hf isClosed_univ isConnected_univ

/-- The unit circle bundle over a connected curve is connected. The
fiber homeomorphisms need not vary continuously with the base point. -/
theorem circleBundle_connected [ConnectedSpace B] (p : S → B)
    (hc : Continuous p) (ho : IsOpenMap p)
    (e : ∀ b : B, Circle ≃ₜ (p ⁻¹' {b})) : ConnectedSpace S := by
  have hs : Function.Surjective p := fun b => ⟨(e b 1).val, (e b 1).property⟩
  apply connected_of_connected_fibers p hc ho hs
  exact fun b => isConnected_iff_connectedSpace.mpr ((e b).connectedSpace_iff.mp inferInstance)

/-- The local identity in v7, lines 916–921. In normal coordinates with
`r² = |u|² b^(-1/ℓ)`, the expression `|u|^(-2ℓ) b` is purely radial. -/
theorem radial_identity (u : ℂ) {b r : ℝ} {ℓ : ℕ} (hb : 0 < b) (hℓ : 0 < ℓ)
    (hr : r ^ 2 = ‖u‖ ^ 2 * b ^ (-(ℓ : ℝ)⁻¹)) :
    (‖u‖ ^ (2 * ℓ))⁻¹ * b = (r ^ (2 * ℓ))⁻¹ := by
  rw [pow_mul r, hr, mul_pow, Real.rpow_neg hb.le, inv_pow,
    Real.rpow_inv_natCast_pow hb.le hℓ.ne', mul_inv_rev, inv_inv, pow_mul, mul_comm b]

/-- A punctured normal collar `A`, with direction space `S`. This is the
part of the Morse–Bott normal form needed for the level-set argument. -/
structure PolarChart (S : Type*) [TopologicalSpace S] (A : Set X)
    (Φ : X → ℝ) (ℓ : ℕ) where
  radius : ℝ
  positive : 0 < radius
  point : ℝ → S → X
  continuous_slice : ∀ r ∈ Ioo 0 radius, Continuous (point r)
  lands : ∀ r ∈ Ioo 0 radius, ∀ u, point r u ∈ A
  covers : ∀ x ∈ A, ∃ r ∈ Ioo 0 radius, ∃ u, point r u = x
  normal_form : ∀ r ∈ Ioo 0 radius, ∀ u, Φ (point r u) = (r ^ (2 * ℓ))⁻¹

/-- A high value of the radial function selects exactly one positive radius
inside the collar. -/
theorem unique_radius {n : ℕ} (hn : n ≠ 0) {a c : ℝ} (ha : 0 < a)
    (hc : (a ^ n)⁻¹ < c) :
    ∃! r : ℝ, r ∈ Ioo 0 a ∧ (r ^ n)⁻¹ = c := by
  have hp : 0 < a ^ n := pow_pos ha _
  have hcp : 0 < c := (inv_pos.mpr hp).trans hc
  have hmem : c⁻¹ ∈ Ioo ((0 : ℝ) ^ n) (a ^ n) := by
    rw [zero_pow hn]
    exact ⟨inv_pos.mpr hcp, inv_lt_of_inv_lt₀ hp hc⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo ha.le
    ((continuous_id.pow n).continuousOn) hmem
  have heq : (r ^ n)⁻¹ = c := by
    rw [show r ^ n = c⁻¹ from he, inv_inv]
  refine ⟨r, ⟨hr, heq⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  exact (pow_left_inj₀ ht.1.le hr.1.le hn).mp (inv_injective (ht'.trans heq.symm))

/-- On a compact outer region the potential is bounded above. This permits
`W` to be an open punctured neighborhood: the compact set `K` may include its
outer boundary, provided `Φ` is defined continuously there. -/
theorem eventually_level_in_collar {A K W : Set X} {Φ : X → ℝ}
    (hK : IsCompact K) (hΦ : ContinuousOn Φ K) (hW : W ⊆ A ∪ K) :
    ∀ᶠ c : ℝ in atTop, {x ∈ W | Φ x = c} ⊆ A := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hΦ
  filter_upwards [eventually_gt_atTop M] with c hc
  rintro x ⟨hx, hxc⟩
  exact (hW hx).resolve_right fun hk => hc.not_ge (hM ⟨x, hk, hxc⟩)

variable {A K W : Set X} {Φ : X → ℝ} {ℓ : ℕ}

/-- For all sufficiently large `c`, the entire level in `W` is the image
of one slice. Surjectivity onto the level is derived from the normal form. -/
theorem PolarChart.eventually_level_eq_range (P : PolarChart S A Φ ℓ) (hℓ : 0 < ℓ)
    (hA : A ⊆ W) (hW : W ⊆ A ∪ K) (hK : IsCompact K) (hΦ : ContinuousOn Φ K) :
    ∀ᶠ c : ℝ in atTop, ∃ r ∈ Ioo 0 P.radius,
      {x ∈ W | Φ x = c} = Set.range (P.point r) := by
  filter_upwards [eventually_level_in_collar hK hΦ hW,
    eventually_gt_atTop ((P.radius ^ (2 * ℓ))⁻¹)] with c hsub hc
  obtain ⟨r, ⟨hr, he⟩, huniq⟩ := unique_radius
    (Nat.mul_pos (by decide : 0 < 2) hℓ).ne' P.positive hc
  refine ⟨r, hr, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨t, ht, u, rfl⟩ := P.covers x (hsub hx)
    have heq : t = r := huniq t ⟨ht, (P.normal_form t ht u).symm.trans hx.2⟩
    exact ⟨u, by rw [heq]⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨hA (P.lands r hr u), (P.normal_form r hr u).trans he⟩

/-- v7, Lemma 3.1. High levels of Ueda's potential are connected once the
Morse–Bott chart and the unit circle bundle data are supplied. -/
theorem connected_high_levels [ConnectedSpace B] (p : S → B)
    (hc : Continuous p) (ho : IsOpenMap p) (e : ∀ b : B, Circle ≃ₜ (p ⁻¹' {b}))
    (P : PolarChart S A Φ ℓ) (hℓ : 0 < ℓ) (hA : A ⊆ W) (hW : W ⊆ A ∪ K)
    (hK : IsCompact K) (hΦ : ContinuousOn Φ K) :
    ∀ᶠ c : ℝ in atTop, IsConnected {x ∈ W | Φ x = c} := by
  let _ := circleBundle_connected p hc ho e
  filter_upwards [P.eventually_level_eq_range hℓ hA hW hK hΦ] with c h
  obtain ⟨r, hr, he⟩ := h
  rw [he]
  exact isConnected_range (P.continuous_slice r hr)

/-- If the direction bundle is compact, the same slice argument also gives
compactness of the full level, independently of the topology of `W`. -/
theorem compact_high_levels [CompactSpace S] (P : PolarChart S A Φ ℓ) (hℓ : 0 < ℓ)
    (hA : A ⊆ W) (hW : W ⊆ A ∪ K) (hK : IsCompact K) (hΦ : ContinuousOn Φ K) :
    ∀ᶠ c : ℝ in atTop, IsCompact {x ∈ W | Φ x = c} := by
  filter_upwards [P.eventually_level_eq_range hℓ hA hW hK hΦ] with c h
  obtain ⟨r, hr, he⟩ := h
  rw [he]
  exact isCompact_range (P.continuous_slice r hr)

end DivisorNeighborhoods.Collar
