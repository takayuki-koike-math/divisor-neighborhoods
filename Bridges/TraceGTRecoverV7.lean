module

public import Bridges.TraceGTAlgebraV7

/-!
# Higher regularity of the normal second derivative

Use the identity for the normal test function in Lemma 2.3 on a common
smaller ball, and then apply the local Sobolev algebra for smooth multipliers.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model
open _root_.Metric
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ}
local notation "B" => Metric.ball p R

variable {j k : Fin (r+1)} {s : ℝ} {f b d φ : Box r → ℝ}

private def DerivativeOnSide (i : Fin (r+1)) (p : Box r) (s : ℝ) (j : Fin (r+1))
    (f b : Box r → ℝ) : Prop :=
  ∀ φ, NearTest i p s φ → (∫ z, f z * partialR j φ z) = -(∫ z, b z * φ z)

private theorem derivative_small (h : NearD i p j f b) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), DerivativeOnSide i p s j f b := by
  obtain ⟨δ,hδ,hh⟩ := h
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with s hs
  exact fun φ hf => hh φ (hf.mono hs.le)

private theorem integrable_small (i : Fin (r+1)) (h : NearL2 p f) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ φ, NearTest i p s φ → Integrable (fun z => f z * φ z) := by
  obtain ⟨δ,hδ,hf⟩ := h
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with s hs
  intro φ hφ
  have hmem : MemLp φ 2 (volume.restrict (ball p δ)) :=
    (memLp_two_iff_integrable_sq hφ.1.continuous.aestronglyMeasurable).mpr
      (((hφ.1.continuous.continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall p δ)).mono_set ball_subset_closedBall)
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero (hf.integrable_mul hmem)
    (fun _ hz => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun h => hz ((hφ.mono hs.le).2.1 h).1)))

private theorem second_on_side (h₁ : DerivativeOnSide i p s j f b)
    (h₂ : DerivativeOnSide i p s k b d) (hφ : NearTest i p s φ) (hs : s ≤ R) :
    (∫ z in B, f z * partialR j (partialR k φ) z) = ∫ z, d z * φ z := by
  rw [(((hφ.partial k).partial j).mono hs).pair,
    h₁ _ (hφ.partial k),h₂ _ hφ,neg_neg]

private theorem transpose_mul (f a φ : Box r → ℝ) :
    (∫ z, f z * (a * φ) z) = ∫ z, (a * f) z * φ z := by
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.mul_apply]
  ring

private theorem pair_sum (F : Fin (r+1) → Fin (r+1) → Box r → ℝ)
    (hf : ∀ j k, Integrable (fun z => F j k z * φ z)) :
    Integrable (fun z => (∑ j, ∑ k, F j k) z * φ z) ∧
    (∫ z, (∑ j, ∑ k, F j k) z * φ z) = ∑ j, ∑ k, ∫ z, F j k z * φ z := by
  simp only [Finset.sum_apply,Finset.sum_mul]
  have h (j) : Integrable (fun z => ∑ k, F j k z * φ z) :=
    integrable_finsetSum _ fun k _ => hf j k
  refine ⟨integrable_finsetSum _ fun j _ => h j,?_⟩
  rw [integral_finsetSum _ fun j _ => h j]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun k _ => hf j k)

private theorem pair_difference (F G : Fin (r+1) → Fin (r+1) → Box r → ℝ)
    (hg : Integrable (fun z => g z * φ z))
    (hf : ∀ j k, Integrable (fun z => F j k z * φ z))
    (hh : ∀ j k, Integrable (fun z => G j k z * φ z)) :
    (∫ z, (g - (∑ j, ∑ k, F j k) - (∑ j, ∑ k, G j k)) z * φ z) =
      (∫ z, g z * φ z) - (∑ j, ∑ k, ∫ z, F j k z * φ z) -
        (∑ j, ∑ k, ∫ z, G j k z * φ z) := by
  obtain ⟨hf',ef⟩ := pair_sum F hf
  obtain ⟨hh',eh⟩ := pair_sum G hh
  have hi : Integrable (fun z => g z * φ z - (∑ j, ∑ k, F j k) z * φ z) := hg.sub hf'
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub hi hh',integral_sub hg hf',ef,eh]

private theorem coeff_partial {a : Box r → ℝ} (ha : ContDiffOn ℝ ∞ a B) (k : Fin (r+1)) :
    ContDiffOn ℝ ∞ (partialR k a) B :=
  (ha.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem inv_normal (H : HalfBallProblem i p R A g v u) :
    ContDiffOn ℝ ∞ (A i i)⁻¹ B :=
  (H.coeff i i).inv fun z hz => (H.positive z (ball_subset_closedBall hz)).diag_pos.ne'

private theorem normal_germ (H : HalfBallProblem i p R A g v u)
    (q : Fin (r+1) → Box r → ℝ) (w : Fin (r+1) → Fin (r+1) → Box r → ℝ)
    (hq : ∀ j, NearD i p j u (q j)) (hw : ∀ j k, NearD i p k (q j) (w j k))
    (F G : Fin (r+1) → Fin (r+1) → Box r → ℝ)
    (ef : ∀ j k, F j k = partialR k (A j k) * q j)
    (eg : ∀ j k, G j k = if j = i ∧ k = i then 0 else A j k * w j k)
    (hg : NearL2 p g) (hf : ∀ j k, NearL2 p (F j k)) (hh : ∀ j k, NearL2 p (G j k)) :
    NearEq i p ((A i i)⁻¹ * (g - (∑ j, ∑ k, F j k) - (∑ j, ∑ k, G j k))) (w i i) := by
  have hq' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, DerivativeOnSide i p s j u (q j) :=
    eventually_all.mpr fun j => derivative_small (hq j)
  have hw' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j k, DerivativeOnSide i p s k (q j) (w j k) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => derivative_small (hw j k)
  have hf' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j k, ∀ ψ, NearTest i p s ψ →
      Integrable (fun z => F j k z * ψ z) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => integrable_small i (hf j k)
  have hh' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j k, ∀ ψ, NearTest i p s ψ →
      Integrable (fun z => G j k z * ψ z) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => integrable_small i (hh j k)
  have h₀ : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have h₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < R/4 :=
    (eventually_lt_nhds (by linarith [H.radius] : 0 < R/4)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hpos,hs,dq,dw,ig,jf,jg⟩ :=
    (h₀.and (h₁.and (hq'.and (hw'.and ((integrable_small i hg).and (hf'.and hh')))))).exists
  have hs' : s ≤ R := by linarith
  have hsub : ball p s ⊆ B := ball_subset_ball hs'
  refine ⟨s,hpos,fun ψ hψ => ?_⟩
  let θ := (A i i)⁻¹ * ψ
  have hθ : NearTest i p s θ := hψ.mul ((inv_normal H).mono hsub)
  have e₁ (j k) :
      (∫ z in B, u z * partialR j (partialR k (A j k) * θ) z) =
        -(∫ z, F j k z * θ z) := by
    have ht := hθ.mul ((coeff_partial (H.coeff j k) k).mono hsub)
    rw [((ht.partial j).mono hs').pair,dq j _ ht,transpose_mul,ef]
  have e₂ (j k) :
      (if j = i ∧ k = i then 0 else
        ∫ z in B, u z * partialR j (partialR k (A j k * θ)) z) =
        ∫ z, G j k z * θ z := by
    rw [eg]
    split
    · simp
    have ht := hθ.mul ((H.coeff j k).mono hsub)
    rw [second_on_side (dq j) (dw j k) ht hs',transpose_mul]
  have hn := H.normal_formula hψ.1 (hψ.mono hs.le).2.1 hψ.2.2
  dsimp only at hn
  rw [second_on_side (dq i) (dw i i) hψ hs',(hθ.mono hs').pair] at hn
  dsimp only [θ] at e₁ e₂
  simp only [e₁,e₂,Finset.sum_neg_distrib,← sub_eq_add_neg] at hn
  rw [← transpose_mul,pair_difference F G (ig θ hθ)
    (fun j k => jf j k θ hθ) (fun j k => jg j k θ hθ)]
  exact hn.symm

/-- In the higher-order induction, only the normal-normal entry is missing.
The equation identifies it with smooth multiples of the load, the gradient,
and the other Hessian entries, on the positive side up to the face. -/
theorem recover (H : HalfBallProblem i p R A g v u) (m : ℕ) (hg : Regular i p m g)
    (q : Fin (r+1) → Box r → ℝ) (w : Fin (r+1) → Fin (r+1) → Box r → ℝ)
    (hq : ∀ j, NearD i p j u (q j)) (hw : ∀ j k, NearD i p k (q j) (w j k))
    (rq : ∀ j, Regular i p m (q j))
    (rw : ∀ j k, ¬ (j = i ∧ k = i) → Regular i p m (w j k))
    (hl : NearL2 p (w i i)) : Regular i p m (w i i) := by
  let F (j k : Fin (r+1)) := partialR k (A j k) * q j
  let G (j k : Fin (r+1)) := if j = i ∧ k = i then 0 else A j k * w j k
  have hf (j k) : Regular i p m (F j k) :=
    (rq j).mul (coeff_partial (H.coeff j k) k) H.radius
  have hh (j k) : Regular i p m (G j k) := by
    unfold G
    split
    · exact Regular.smooth contDiffOn_const H.radius
    next he => exact (rw j k he).mul (H.coeff j k) H.radius
  have hf' : Regular i p m (∑ j, ∑ k, F j k) :=
    Regular.sum _ fun j => Regular.sum _ (hf j)
  have hh' : Regular i p m (∑ j, ∑ k, G j k) :=
    Regular.sum _ fun j => Regular.sum _ (hh j)
  exact (((hg.sub hf').sub hh').mul (inv_normal H) H.radius).of_eq hl
    (normal_germ H q w hq hw F G (fun _ _ => rfl) (fun _ _ => rfl) hg.base
      (fun j k => (hf j k).base) (fun j k => (hh j k).base))

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
