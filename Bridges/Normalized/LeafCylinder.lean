module

public import Bridges.Normalized.StripTest
public import Bridges.Normalized.CylinderMaximum
public import Bridges.Normalized.StripIndices

/-!
# The compact leaf cylinder in Koike–Ogawa §5

A finite orbit determines a cylinder whose height is the number of steps.
The selected representative may jump at integral heights. On each open
strip we compare it with a fixed holomorphic lift, using the actual overlap
relation of the marked ANNS suspension.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.OneVariable _root_.Metric Real Filter Set
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- The pullback to a finite leaf cylinder, including both boundary
circles and every seam. -/
theorem leaf_cylinder {z : Circle} (T : StripTest z) {w : ℕ → ℂ} {n : ℕ}
    (hw : ∀ j, j < n → holonomy z (w j) = w (j + 1))
    (hn : ∀ j, j ≤ n → w j ≠ 0)
    (hu : ∀ j, j ≤ n → ∀ a : ℂ, a.im ∈ Icc (0 : ℝ) 1 → (a,w j) ∈ T.U)
    : ∃ F : ℂ → ℝ, ContinuousOn F {p : ℂ | 0 ≤ p.im ∧ p.im ≤ (n : ℝ)} ∧
      Function.Periodic F 1 ∧
      SubharmonicOn (Disc.finite F) {p : ℂ | 0 < p.im ∧ p.im < (n : ℝ)} ∧
      ∀ {p : ℂ} {j : ℕ}, j ≤ n → p.im = j → F p = T.f (band j p,w j) := by
  let S := {p : ℂ | 0 ≤ p.im ∧ p.im ≤ (n : ℝ)}
  let D := {p : ℂ | 0 < p.im ∧ p.im < (n : ℝ)}
  have hD : IsOpen D := isOpen_Ioo.preimage Complex.continuous_im
  have hDS : D ⊆ S := fun _ h => ⟨h.1.le,h.2.le⟩
  let γ := fun (j : ℕ) (p : ℂ) => (band j p,w j)
  let V := fun j => γ j ⁻¹' T.U
  have hγ (j : ℕ) (p : ℂ) : AnalyticAt ℂ (γ j) p :=
    (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  have co (j : ℕ) : Continuous (γ j) := continuous_iff_continuousAt.mpr fun p =>
    (hγ j p).continuousAt
  have op (j : ℕ) : IsOpen (V j) := T.op.preimage (co j)
  have mem {p : ℂ} (hp : p ∈ S) : p ∈ V (row n p) :=
    hu _ (row_le n p) _ (row_mem hp)
  let F := fun p : ℂ => if p ∈ S then T.f (γ (row n p) p) else 0
  -- On each overlap one may use the fixed lift γ j even across a seam.
  have lift {p : ℂ} (hp : p ∈ S) {j : ℕ} (hj : j ≤ n) (hv : p ∈ V j) :
      F p = (T.f ∘ γ j) p := by
    rw [show F p = T.f (γ (row n p) p) from ite_eq_left hp]
    have h₁ := T.sub (mem hp)
    have h₂ := T.sub hv
    exact (T.sat (mem hp) h₂ (band_rel hw (row_le n p) hj h₁.1 h₂.1)).2.2
  have cf (j : ℕ) (hj : j ≤ n) : ContinuousOn (T.f ∘ γ j) (V j) := by
    apply WithTop.isEmbedding_coe.continuousOn_iff.mpr
    refine (T.cont.comp (co j).continuousOn (fun _ h => h)).congr ?_
    exact fun p hp => (T.agrees _ hp (hn j hj)).symm
  have hc : ContinuousOn F S := by
    intro p hp
    have hv := (op _).mem_nhds (mem hp)
    apply ((cf _ (row_le n p)).continuousAt hv).continuousWithinAt.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hv] with t ht hv'
    exact lift ht (row_le n p) hv'
  have hs : SubharmonicOn (Disc.finite F) D := by
    apply (Disc.finite_iff hD (hc.mono hDS)).mpr
    intro p hp
    let j := row n p
    have hj : j ≤ n := row_le n p
    have hv : p ∈ V j := mem (hDS hp)
    have hd := T.disc (op j) (γ j) (fun t _ => hγ j t) (fun _ h => ⟨h,hn j hj⟩)
    filter_upwards [small_discs ((hD.inter (op j)).mem_nhds
      (show p ∈ D ∩ V j from ⟨hp,hv⟩))] with r hr
    have eq : EqOn F (T.f ∘ γ j) (sphere p |r|) := by
      rw [abs_of_pos hr.1]
      intro t ht
      have h := hr.2 (sphere_subset_closedBall ht)
      exact lift (hDS h.1) hj h.2
    rw [lift (hDS hp) hj hv, circleAverage_congr_sphere eq]
    exact Disc.mean (cf j hj) hd ⟨hr.1,fun _ ht => (hr.2 ht).2⟩
  have hp : Function.Periodic F 1 := by
    intro p
    have e : p + 1 ∈ S ↔ p ∈ S := by simp [S]
    by_cases h : p ∈ S
    · have hv := mem (e.mpr h)
      rw [row_add] at hv
      rw [lift (e.mpr h) (row_le n p) hv, lift h (row_le n p) (mem h)]
      apply (T.sat hv (T.sub (mem h)) ?_).2.2
      change (MarkedFiber.model z).Related (band (row n p) (p+1),w (row n p)) _
      rw [show band (row n p) (p+1) = band (row n p) p + 1 by unfold band; ring]
      exact shift_add_rel _ _ _
    · simp only [F,ite_eq_right h,ite_eq_right (mt e.mp h)]
  have level {p : ℂ} {j : ℕ} (hj : j ≤ n) (h : p.im = j) :
      F p = T.f (band j p,w j) := by
    have hS : p ∈ S := by
      simp only [S,mem_ofPred_eq,h]
      exact ⟨by positivity,by exact_mod_cast hj⟩
    apply lift hS hj
    apply hu j hj
    simp [band_im,h]
  exact ⟨F,hc,hp,hs,@level⟩

/-- Comparison between the two end circles of a finite orbit, away from
the zero section. No bound is required at the intermediate orbit points. -/
theorem leaf_bound {z : Circle} (T : StripTest z) {w : ℕ → ℂ} {m n : ℕ} (hm : m < n)
    (hw : ∀ j, j < n → holonomy z (w j) = w (j + 1))
    (hn : ∀ j, j ≤ n → w j ≠ 0)
    (hu : ∀ j, j ≤ n → ∀ a : ℂ, a.im ∈ Icc (0 : ℝ) 1 → (a,w j) ∈ T.U)
    {M : ℝ} (h0 : ∀ a : ℂ, a.im = 0 → T.f (a,w 0) ≤ M)
    (ht : ∀ a : ℂ, a.im = 0 → T.f (a,w n) ≤ M) : T.f (0,w m) ≤ M := by
  obtain ⟨F,hc,hp,hs,level⟩ := leaf_cylinder T hw hn hu
  have ha (p : ℂ) (h : p.im = 0) : F p ≤ M := by
    rw [level (Nat.zero_le n) (by simpa using h)]
    exact h0 _ (by simp [band_im,h])
  have hb (p : ℂ) (h : p.im = n) : F p ≤ M := by
    rw [level le_rfl h]
    exact ht _ (by simp [band_im,h])
  have hpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have hmid : ((m : ℂ) * Complex.I).im = m := by simp
  have bound := cylinder_bound hpos hc hp hs ha hb
    (z := (m : ℂ) * Complex.I) (by rw [hmid]; exact ⟨by positivity,by exact_mod_cast hm.le⟩)
  simpa only [level hm.le hmid,band,sub_self] using bound

end DivisorNeighborhoods.Gamma.Family.Tubes
