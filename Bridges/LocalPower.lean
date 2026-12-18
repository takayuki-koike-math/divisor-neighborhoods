module

public import Bridges.Reference
public import Bridges.Punctured

/-!
# Local equations and the one-sided power bound in Theorem 1.3

We use the actual equation of the divisor with its multiplicities. No
lower growth bound is needed, and the support need not be smooth.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Kahler
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {M : Type} [TopologicalSpace M] {x : M} {Y : Set M} {β : ℝ}
    {u r s a : M → ℝ}

/-- Upper bound at one point, through the complement of `Y`. -/
def PowerBoundAt (Y : Set M) (u r : M → ℝ) (β : ℝ) (x : M) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, y ∉ Y → u y ≤ B * r y ^ (-β)

/-- The change of local frame is a continuous, nonvanishing factor.
This direction absorbs the factor into the upper constant. -/
theorem PowerBoundAt.transfer (hs : PowerBoundAt Y u s β x)
    (hr : ∀ᶠ y in 𝓝 x, 0 ≤ r y) (hc : ContinuousAt a x) (ha : 0 < a x)
    (he : ∀ᶠ y in 𝓝 x, s y = a y * r y) : PowerBoundAt Y u r β x := by
  obtain ⟨B,hB,hb⟩ := hs
  have hp : 0 < a x ^ (-β) := Real.rpow_pos_of_pos ha _
  have hu : ∀ᶠ y in 𝓝 x, a y ^ (-β) < a x ^ (-β) + 1 :=
    (hc.rpow_const (p := -β) (Or.inl ha.ne')).tendsto.eventually_lt_const (by linarith)
  refine ⟨B * (a x ^ (-β) + 1),mul_pos hB (by linarith),?_⟩
  filter_upwards [hr,hb,hu,he,hc.tendsto.eventually_const_lt ha] with y hy hb' hy' he' hpos
  intro h
  apply (hb' h).trans
  rw [he',Real.mul_rpow hpos.le hy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy'.le hB.le)
    (Real.rpow_nonneg hy _)

theorem powerBoundAt_iff (hr : ∀ᶠ y in 𝓝 x, 0 ≤ r y)
    (hc : ContinuousAt a x) (ha : 0 < a x) (he : ∀ᶠ y in 𝓝 x, s y = a y * r y) :
    PowerBoundAt Y u s β x ↔ PowerBoundAt Y u r β x := by
  refine ⟨fun h => h.transfer hr hc ha he,fun h =>
    h.transfer ?_ (hc.inv₀ ha.ne') (inv_pos.mpr ha) ?_⟩
  · filter_upwards [hr,he,hc.tendsto.eventually_const_lt ha] with y hy he' hp
    exact he'.symm ▸ mul_nonneg hp.le hy
  · filter_upwards [he,hc.tendsto.eventually_const_lt ha] with y hy hp
    rw [hy,Pi.inv_apply,inv_mul_cancel_left₀ hp.ne']

/-- Compactness turns the individual constants into a single bound. -/
theorem uniform_power_iff (hY : IsCompact Y) (hr : ∀ y, 0 ≤ r y) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, u y ≤ B * r y ^ (-β)) ↔
      ∀ x ∈ Y, PowerBoundAt Y u r β x := by
  simp only [punctured,eventually_inf_principal,eventually_nhdsSet_iff_forall,mem_compl_iff]
  constructor
  · rintro ⟨B,hB,h⟩ x hx
    exact ⟨B,hB,h x hx⟩
  intro hh
  let V (n : ℕ) := interior {y | y ∉ Y → u y ≤ (n : ℝ) * r y ^ (-β)}
  have hc : Y ⊆ ⋃ n, V n := by
    intro x hx
    obtain ⟨B,_,hb⟩ := hh x hx
    obtain ⟨n,hn⟩ := exists_nat_gt B
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hb] with y hy
    exact fun h => (hy h).trans (mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg (hr y) _))
  obtain ⟨t,ht⟩ := hY.elim_finite_subcover V (fun _ => isOpen_interior) hc
  let N := t.sup id + 1
  refine ⟨(N : ℝ),by unfold N; positivity,?_⟩
  intro x hx
  obtain ⟨n,hn,hy⟩ := mem_iUnion₂.mp (ht hx)
  have hle : n ≤ N := le_trans (Finset.le_sup (f := id) hn) (Nat.le_succ _)
  filter_upwards [isOpen_interior.eventually_mem hy] with y hmem
  have hh' : y ∉ Y → u y ≤ (n : ℝ) * r y ^ (-β) := interior_subset hmem
  exact fun h => (hh' h).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
    (Real.rpow_nonneg (hr y) _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ y : M, ∃ i, y ∈ W i) (D : Equations Y L)

/-- At each point one local defining equation suffices. -/
def Equations.LocalPower (D : Equations Y L) (u : M → ℝ) (β : ℝ) : Prop :=
  ∀ x ∈ Y, ∃ i, x ∈ W i ∧ PowerBoundAt Y u (fun y => ‖D.w i y‖) β x

namespace Reference
variable (H : Reference L)

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
theorem radius_formula {i : J} (hx : x ∈ W i) :
    H.radius cover D x = √(H.r i x) * ‖D.w i x‖ := by
  have hp : 0 ≤ H.radius cover D x := (H.metric cover).metricNorm_nonneg x _
  rw [← Real.sqrt_sq hp,H.radius_sq cover D hx,Real.sqrt_mul (H.pos i x hx).le,
    Real.sqrt_sq (norm_nonneg _)]

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
theorem local_power_iff {i : J} (hx : x ∈ W i) :
    PowerBoundAt Y u (H.radius cover D) β x ↔
      PowerBoundAt Y u (fun y => ‖D.w i y‖) β x :=
  powerBoundAt_iff (Eventually.of_forall fun _ => norm_nonneg _)
    ((H.smooth i).continuousOn.continuousAt ((L.isOpen i).mem_nhds hx)).sqrt
    (Real.sqrt_pos.mpr (H.pos i x hx))
    (((L.isOpen i).eventually_mem hx).mono fun _ h => H.radius_formula cover D h)

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
/-- The global one-sided estimate is equivalent to local estimates for
the holomorphic equations. This also covers nonreduced divisors. -/
theorem power_iff (hY : IsCompact Y) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, u y ≤ B * H.radius cover D y ^ (-β)) ↔
      D.LocalPower u β := by
  rw [uniform_power_iff (r := H.radius cover D) hY (fun y => (H.metric cover).metricNorm_nonneg y (D.sectionD cover y))]
  constructor
  · intro he z hz
    obtain ⟨i,hi⟩ := cover z
    exact ⟨i,hi,(H.local_power_iff cover D hi).mp (he z hz)⟩
  intro he z hz
  obtain ⟨i,hi,hp⟩ := he z hz
  exact (H.local_power_iff cover D hi).mpr hp

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
theorem power_independent (H' : Reference L) (hY : IsCompact Y) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, u y ≤ B * H.radius cover D y ^ (-β)) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ y in punctured Y, u y ≤ C * H'.radius cover D y ^ (-β)) :=
  (H.power_iff cover D hY).trans (H'.power_iff cover D hY).symm

end Reference
end DivisorNeighborhoods
