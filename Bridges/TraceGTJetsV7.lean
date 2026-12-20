module
public import Bridges.TraceGTGermV7

/-!
# First and second derivatives for the regularity induction

Keep the actual L² limits of the gradients. These representatives
also occur in the differentiated Dirichlet problem.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open Divergence _root_.Metric
open scoped InnerProductSpace
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} (H : HalfBallProblem i p R A g v u)


local notation "B" => Metric.ball p R
local notation "μB" => volume.restrict (Metric.ball p R)

structure Jets (H : HalfBallProblem i p R A g v u)
    (q : Fin (r+1) → Lp ℝ 2 μB) (w : Fin (r+1) → Fin (r+1) → Lp ℝ 2 μB) : Prop where
  grad : ∀ j, Tendsto (fun a => (H.partial_memLp j a).toLp _) atTop (𝓝 (q j))
  first : ∀ j, ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ B →
    (∫ z in B, u z * partialR j ψ z) = -(∫ z in B, q j z * ψ z)
  second : ∀ j k, ∀ ψ : Box r → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆
    Metric.ball p (R/4) ∩ {z | 0 < z i} → HasCompactSupport ψ →
    (∫ z in B, u z * partialR j (partialR k ψ) z) = ∫ z in B, w j k z * ψ z

theorem jets : ∃ q w, Jets H q w := by
  choose q hq using H.weak_partial
  choose w hw using H.second_weak
  exact ⟨q,w,fun j => (hq j).2.1,fun j => (hq j).2.2,hw⟩

include H in
theorem value_l2 : NearL2 p u := by
  obtain ⟨b,hb,_⟩ := H.scalar_limit
  exact ⟨R,H.radius,(Lp.memLp b).ae_eq hb⟩

variable {hP : HalfBallProblem i p R A g v u}
    {q : Fin (r+1) → Lp ℝ 2 (volume.restrict (Metric.ball p R))}
    {w : Fin (r+1) → Fin (r+1) → Lp ℝ 2 (volume.restrict (Metric.ball p R))}

theorem Jets.d₁ (J : Jets (r := r) (p := p) (R := R) hP q w) (j : Fin (r+1)) : NearD i p j u (q j) := by
  refine ⟨R,hP.radius,fun φ hφ => ?_⟩
  rw [← (hφ.partial j).pair u,← hφ.pair (q j)]
  exact J.first j φ hφ.1 (hφ.2.1.trans inter_subset_left)

theorem Jets.d₂ (J : Jets (r := r) (p := p) (R := R) hP q w) (j k : Fin (r+1)) : NearD i p k (q j) (w j k) := by
  refine ⟨R/4,by linarith [hP.radius],fun φ hφ => ?_⟩
  have hf := hφ.mono (show R/4 ≤ R by linarith [hP.radius])
  have h := J.first j _ (hf.partial k).1 ((hf.partial k).2.1.trans inter_subset_left)
  rw [J.second j k _ hφ.1 hφ.2.1 hφ.2.2] at h
  rw [← (hf.partial k).pair (q j),← hf.pair (w j k)]
  rw [h,neg_neg]

theorem Jets.regular_one (J : Jets (r := r) (p := p) (R := R) hP q w) {m : ℕ} (hu : Regular i p (m+1) u)
    (j : Fin (r+1)) : Regular i p m (q j) :=
  hu.derivative ⟨R,hP.radius,Lp.memLp _⟩ (J.d₁ j)

theorem Jets.regular_two (J : Jets (r := r) (p := p) (R := R) hP q w) {m : ℕ} (hu : Regular i p (m+2) u)
    (j k : Fin (r+1)) : Regular i p m (w j k) :=
  (J.regular_one hu j).derivative ⟨R,hP.radius,Lp.memLp _⟩ (J.d₂ j k)

include H in
theorem regular_two : Regular i p 2 u := by
  obtain ⟨q,w,J⟩ := H.jets
  refine ⟨H.value_l2,fun j => ⟨q j,J.d₁ j,⟨R,H.radius,Lp.memLp _⟩,fun k =>
    ⟨w j k,J.d₂ j k,?_⟩⟩⟩
  exact (show NearL2 p (w j k) from ⟨R,H.radius,Lp.memLp _⟩)

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
