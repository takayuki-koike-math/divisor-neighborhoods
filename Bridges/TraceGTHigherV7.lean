module
public import Bridges.TraceGTStepV7
public import Bridges.TraceGTRecoverV7

/-!
# Higher boundary estimates for Lemma 2.3

Differentiate tangentially on a smaller ball. The differentiated
equation has the same principal part, and its commutator only uses
derivatives covered by the induction hypothesis. Recover pure normal
derivatives from the original equation. All orders are local at the
face, with no uniform estimate in the order.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open Divergence _root_.Metric
open scoped InnerProductSpace
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} (H : HalfBallProblem i p R A g v u)


variable {m : ℕ}

private theorem coeff_d {a : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a (Metric.ball p R))
    (j : Fin (r+1)) : ContDiffOn ℝ ∞ (partialR j a) (Metric.ball p R) :=
  (ha.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

include H in
theorem load_regular (t : Fin (r+1)) {d : Box r → ℝ} {q : Fin (r+1) → Box r → ℝ}
    {w : Fin (r+1) → Fin (r+1) → Box r → ℝ} (hd : Regular i p m d)
    (hq : ∀ j, Regular i p m (q j)) (hw : ∀ j k, Regular i p m (w j k)) :
    Regular i p m (differentiatedLoad A t d q w) := by
  let F := fun j k => partialR t (A j k) * w j k +
    partialR k (partialR t (A j k)) * q j
  have he : differentiatedLoad A t d q w = d - ∑ j, ∑ k, F j k := by
    ext z
    simp only [differentiatedLoad,Pi.sub_apply,Finset.sum_apply,F,Pi.add_apply,Pi.mul_apply]
  rw [he]
  refine hd.sub (Regular.sum Finset.univ fun j => Regular.sum Finset.univ fun k => ?_)
  have hc := coeff_d (H.coeff j k) t
  exact ((hw j k).mul hc H.radius).add ((hq j).mul (coeff_d hc k) H.radius)

/-- The induction hypothesis applies on smaller balls and with new
loads for the same divergence-form operator. -/
private def Gain (i : Fin (r+1)) (p : Box r)
    (A : Fin (r+1) → Fin (r+1) → Box r → ℝ) (m : ℕ) : Prop :=
  ∀ {R : ℝ} {g : Box r → ℝ} {v : ℕ → Box r → ℝ} {u : Box r → ℝ},
    HalfBallProblem i p R A g v u → Regular i p m g → Regular i p (m+2) u

include H in
private theorem gain_tangent (ih : Gain i p A m) (hg : Regular i p (m+1) g)
    (hu : Regular i p (m+2) u) {t : Fin (r+1)} (ht : t ≠ i)
    {f : Box r → ℝ} (hf : NearL2 p f) (hd : NearD i p t u f) : Regular i p (m+2) f := by
  obtain ⟨S,hS,hle,d,hr,hd'⟩ := local_load hg t H.radius
  have h := H.shrink hS hle
  obtain ⟨q,w,J⟩ := h.jets
  obtain ⟨y,hy⟩ := J.tangent ht hd'
  have hl := h.load_regular t (q := fun j => q j) (w := fun j k => w j k)
    hr (fun j => (J.regular_one hu j).down) (J.regular_two hu)
  exact (ih hy hl).of_eq hf ((J.d₁ t).unique hd)

private theorem gain_succ (ih : Gain i p A m) : Gain i p A (m+1) := by
  intro R g v u H hg
  obtain ⟨q,w,J⟩ := H.jets
  have hu := ih H hg.down
  have ht (j) (hj : j ≠ i) : Regular i p (m+2) (q j) :=
    H.gain_tangent ih hg hu hj ⟨R,H.radius,Lp.memLp _⟩ (J.d₁ j)
  have hmix (j k) (hj : ¬ (j = i ∧ k = i)) : Regular i p (m+1) (w j k) := by
    have hl : NearL2 p (w j k) := ⟨R,H.radius,Lp.memLp _⟩
    by_cases h : j = i
    · exact (ht k (fun hk => hj ⟨h,hk⟩)).derivative hl
        ((J.d₁ j).commute (J.d₂ j k) (J.d₁ k))
    exact (ht j h).derivative hl (J.d₂ j k)
  have hnn := H.recover (m+1) hg (fun j => q j) (fun j k => w j k)
    J.d₁ J.d₂ (J.regular_one hu) hmix ⟨R,H.radius,Lp.memLp _⟩
  refine ⟨H.value_l2,fun j => ⟨q j,J.d₁ j,⟨R,H.radius,Lp.memLp _⟩,
    fun k => ⟨w j k,J.d₂ j k,?_⟩⟩⟩
  by_cases h : j = i ∧ k = i
  · obtain ⟨rfl,rfl⟩ := h
    exact hnn
  exact hmix j k h

include H in
/-- The local integer-order gain used in v7, Lemma 2.3. -/
theorem boundary_regular (m : ℕ) (hg : Regular i p m g) : Regular i p (m+2) u := by
  have h (k : ℕ) : Gain i p A k := by
    induction k with
    | zero => exact fun h _ => h.regular_two
    | succ k ih => exact gain_succ ih
  exact h m H hg

include H in
theorem all_orders (hg : ContDiffOn ℝ ∞ g (Metric.ball p R)) (m : ℕ) :
    Regular i p m u :=
  (H.boundary_regular m (Regular.smooth hg H.radius)).down.down

include H in
theorem all_orders_at (hg : ContDiffOn ℝ ∞ g (Metric.ball p R)) {x : Box r}
    (hx : x ∈ Metric.ball p R) (m : ℕ) : Regular i x m u := by
  obtain ⟨S,hs,h⟩ := H.recenter hx
  exact h.all_orders (hg.mono hs) m

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
