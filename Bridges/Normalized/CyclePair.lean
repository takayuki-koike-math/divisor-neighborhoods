module

public import Bridges.Normalized.GammaExample

/-!
# Iterates in the local coordinates of the quadratic holonomy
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


namespace Cycle

variable {f g : ℂ → ℂ} {x : ℂ} {m : ℕ} {ε : ℝ}

/-- Both directions are taken on one small disk. The inverse identities
only require the initial point to be in that disk. -/
structure Pair (f g : ℂ → ℂ) (ε : ℝ) : Prop where
  fixed : f 0 = 0
  back : g 0 = 0
  hol : ∀ a, ‖a‖ < ε → AnalyticAt ℂ f a
  inv : ∀ a, ‖a‖ < ε → AnalyticAt ℂ g a
  left : ∀ a, ‖a‖ < ε → g (f a) = a
  right : ∀ a, ‖a‖ < ε → f (g a) = a

theorem Pair.flip (H : Pair f g ε) : Pair g f ε :=
  ⟨H.back,H.fixed,H.inv,H.hol,H.right,H.left⟩

/-- The partial homeomorphism in the marking supplies the analytic inverse. -/
theorem local_pair (z : Circle) {r : ℝ} (hr : 0 < r) :
    ∃ (g : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ ε ≤ r ∧ Pair (holonomy z) g ε := by
  let S := MarkedFiber.model z
  have hs : (0 : ℂ) ∈ S.f.source := S.zero.2
  have hz : S.f 0 = 0 := by rw [show (S.f : ℂ → ℂ) = _ from MarkedFiber.fiber z,holonomy_zero]
  have ht := S.f.map_source hs
  rw [hz] at ht
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    ((S.f.open_source.inter S.f.open_target).mem_nhds (show (0 : ℂ) ∈ S.f.source ∩ S.f.target from ⟨hs,ht⟩))
  have mem (a : ℂ) (ha : ‖a‖ < min ε r) : a ∈ S.f.source ∩ S.f.target :=
    h (by simpa using (lt_min_iff.mp ha).1)
  refine ⟨S.f.symm,min ε r,lt_min hε hr,min_le_right _ _,?_⟩
  rw [← MarkedFiber.fiber]
  have he := S.f.left_inv hs
  rw [hz] at he
  exact ⟨hz,he,fun a ha => S.germ.regular _ (mem a ha).1,
    fun a ha => S.germ.inverse _ (mem a ha).2,
    fun a ha => S.f.left_inv (mem a ha).1,fun a ha => S.f.right_inv (mem a ha).2⟩

theorem Pair.iterate (H : Pair f g ε)
    (h : ∀ j : ℕ, j < m → ‖f^[j] x‖ < ε) : AnalyticAt ℂ (f^[m]) x := by
  induction m with
  | zero => exact analyticAt_id
  | succ m ih =>
    rw [Function.iterate_succ']
    exact (H.hol _ (h m (by omega))).comp (ih fun j hj => h j (by omega))

theorem Pair.cancel (H : Pair f g ε)
    (h : ∀ j : ℕ, j < m → ‖f^[j] x‖ < ε) : g^[m] (f^[m] x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' f,Function.iterate_succ_apply g,H.left _ (h m (by omega))]
    exact ih fun j hj => h j (by omega)

theorem Pair.reverse (H : Pair f g ε) (hp : f^[m] x = x)
    (h : ∀ j : ℕ, j ≤ m → ‖f^[j] x‖ < ε) :
    g^[m] x = x ∧ (∀ j : ℕ, j ≤ m → ‖g^[j] x‖ < ε) ∧
      ‖deriv (g^[m]) x‖ * ‖deriv (f^[m]) x‖ = 1 := by
  have hrev (j : ℕ) (hj : j ≤ m) : g^[j] x = f^[m - j] x := by
    have e : f^[j] (f^[m-j] x) = x := by
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le hj,hp]
    have hc : g^[j] (f^[j] (f^[m-j] x)) = f^[m-j] x :=
      H.cancel fun i hi => by rw [← Function.iterate_add_apply]; exact h _ (by omega)
    rwa [e] at hc
  have hg (j : ℕ) (hj : j ≤ m) : ‖g^[j] x‖ < ε := by
    rw [hrev j hj]; exact h _ (by omega)
  refine ⟨by simpa using hrev m le_rfl,hg,?_⟩
  have he : g^[m] ∘ f^[m] =ᶠ[𝓝 x] id := by
    have hu : ∀ᶠ y in 𝓝 x, ∀ j ∈ Iio m, ‖f^[j] y‖ < ε := by
      apply (eventually_all_finite (finite_Iio m)).mpr
      intro j hj
      have ha := H.iterate (m := j) (x := x) fun i hi => h i (hi.le.trans (le_of_lt hj))
      exact ha.continuousAt.norm.eventually (gt_mem_nhds (h j (le_of_lt hj)))
    filter_upwards [hu] with y hy using H.cancel hy
  have hf' := (H.iterate (m := m) (x := x) (fun j hj => h j hj.le)).differentiableAt
  have hg' : DifferentiableAt ℂ (g^[m]) (f^[m] x) := by
    rw [hp]; exact (H.flip.iterate (fun j hj => hg j hj.le)).differentiableAt
  have e := (hg'.hasDerivAt.comp x hf'.hasDerivAt).deriv
  rw [he.deriv_eq,deriv_id,hp] at e
  rw [← norm_mul,← e,norm_one]

end Cycle

end DivisorNeighborhoods.Gamma.Family.Tubes
