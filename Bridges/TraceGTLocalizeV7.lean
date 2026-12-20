module

public import Bridges.TraceGTAlgebraV7

/-!
# Localizing all weak derivatives up to the face

A finite partition subordinate to the neighbourhoods carrying weak
derivatives gives one compactly supported representative. The sum of the
weights is one on a neighbourhood of the support of the original function.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Divergence
open scoped Topology ContDiff Classical Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model
open _root_.Metric
variable {r : ℕ} {i j : Fin (r+1)} {p : Box r} {R : ℝ}
    {f d φ χ : Box r → ℝ}

private theorem weights (hs : HasCompactSupport f) (ρ : Box r → ℝ) (hρ : ∀ x, 0 < ρ x) :
    ∃ (s : Finset (Box r)) (χ : ↥s → Box r → ℝ),
      (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k, HasCompactSupport (χ k)) ∧
      (∀ k, tsupport (χ k) ⊆ ball k.val (ρ k.val)) ∧
      ∀ x ∈ tsupport f, ∀ᶠ y in 𝓝 x, ∑ k, χ k y = 1 := by
  have hc : IsCompact (tsupport f) := hs
  obtain ⟨s,hs'⟩ := hc.elim_finite_subcover (fun x => ball x (ρ x)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hρ x)⟩)
  let V (k : ↥s) := ball k.val (ρ k.val)
  have hv : tsupport f ⊆ ⋃ k, V k := by
    intro x hx
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp (hs' hx)
    exact mem_iUnion.mpr ⟨⟨k,hk⟩,hk'⟩
  obtain ⟨W,hW,hsub,hcl⟩ := normal_exists_closure_subset (isClosed_tsupport f)
    (isOpen_iUnion (fun k => (isOpen_ball : IsOpen (V k)))) hv
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Box r)
    isClosed_closure V (fun _ => isOpen_ball) hcl
  refine ⟨s,fun k => χ k,fun k => contMDiff_iff_contDiff.mp (χ k).contMDiff,?_,hχ,?_⟩
  · exact fun k => (isCompact_closedBall k.val (ρ k.val)).of_isClosed_subset
      (isClosed_tsupport _) ((hχ k).trans ball_subset_closedBall)
  intro x hx
  filter_upwards [hW.mem_nhds (hsub hx)] with y hy
  exact χ.sum_finsupport' y (subset_closure hy) (Finset.subset_univ _)

private theorem compact_sum {α : Type*} (s : Finset α) {F : α → Box r → ℝ}
    (h : ∀ a, HasCompactSupport (F a)) : HasCompactSupport (∑ a ∈ s, F a) := by
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

private theorem weighted_memLp (hf : MemLp f 2 (volume.restrict (ball p R)))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ ball p R) :
    MemLp (χ * f) 2 volume := by
  have hχ' : MemLp χ ⊤ (volume.restrict (ball p R)) :=
    hχ.continuous.memLp_of_hasCompactSupport hc
  have hs' : Function.support (χ * f) ⊆ ball p R :=
    (subset_tsupport _).trans (tsupport_mul_subset_left.trans hs)
  have h : MemLp ((ball p R).indicator (χ * f)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hχ'.mul hf)
  rwa [indicator_eq_self.mpr hs'] at h

/-- Compact support turns the local square integrability into a global
bound, including the two sides of the face. -/
theorem localized_memLp (hs : HasCompactSupport f) (hr : ∀ p m, Regular i p m f) :
    MemLp f 2 volume := by
  choose ρ hρ hf using fun p => (hr p 0).base
  obtain ⟨s,χ,hχ,hc,hsub,h1⟩ := weights hs ρ hρ
  have he : (∑ k, χ k * f) = f := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,← Finset.sum_mul]
    by_cases h : x ∈ tsupport f
    · rw [(h1 x h).self_of_nhds,one_mul]
    rw [image_eq_zero_of_notMem_tsupport h,mul_zero]
  have hm : MemLp (∑ k, χ k * f) 2 volume :=
    memLp_finsetSum' _ fun k _ => weighted_memLp (hf k.val) (hχ k) (hc k) (hsub k)
  rwa [he] at hm

private theorem local_representative (hr : ∀ p m, Regular i p m f) (j : Fin (r+1))
    (p : Box r) : ∃ (d : Box r → ℝ) (R : ℝ), 0 < R ∧
      MemLp d 2 (volume.restrict (ball p R)) ∧
      ∀ φ, NearTest i p R φ →
        (∫ z, f z * partialR j φ z) = -(∫ z, d z * φ z) := by
  obtain ⟨d,hd,h⟩ := (hr p 1).2 j
  obtain ⟨R,hR,hr'⟩ := hd
  obtain ⟨S,hS,hs⟩ := h.base
  exact ⟨d,min R S,lt_min hR hS,hs.mono_measure
    (Measure.restrict_mono_set _ (ball_subset_ball (min_le_right R S))),
    fun φ hφ => hr' φ (hφ.mono (min_le_left R S))⟩

private theorem split_test {α : Type*} [Fintype α] (χ : α → Box r → ℝ)
    (hc : ∀ k, ContDiff ℝ ∞ (χ k))
    (h1 : ∀ x ∈ tsupport f, ∀ᶠ y in 𝓝 x, ∑ k, χ k y = 1)
    (hf : MemLp f 2 volume) (j : Fin (r+1)) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    (∫ z, f z * partialR j φ z) = ∑ k, ∫ z, f z * partialR j (χ k * φ) z := by
  have h (k) : Integrable (fun z => f z * partialR j (χ k * φ) z) := by
    have hc' : ContDiff ℝ ∞ (partialR j (χ k * φ)) :=
      (((hc k).mul hφ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact hf.integrable_mul (hc'.continuous.memLp_of_hasCompactSupport (p := 2)
      ((show HasCompactSupport (χ k * φ) from hφc.mul_left).fderiv_apply ℝ _))
  rw [← integral_finsetSum _ (fun k _ => h k)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Finset.mul_sum]
  by_cases hz : z ∈ tsupport f
  · have he : φ =ᶠ[𝓝 z] (fun y => ∑ k, (χ k * φ) y) := by
      filter_upwards [h1 z hz] with y hy
      simp only [Pi.mul_apply,← Finset.sum_mul,hy,one_mul]
    have hd (k) (_ : k ∈ Finset.univ) :
        DifferentiableAt ℝ (χ k * φ) z := ((hc k).mul hφ).differentiable (by simp) z
    rw [partialR,he.fderiv_eq,fderiv_fun_sum hd,sum_apply]
    rfl
  rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]

private theorem sum_pair {α : Type*} [Fintype α] (d : α → Box r → ℝ)
    (hd : ∀ k, MemLp (d k) 2 volume) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z, (∑ k, d k) z * φ z) = ∑ k, ∫ z, d k z * φ z := by
  simp only [Finset.sum_apply,Finset.sum_mul]
  exact integral_finsetSum _ fun k _ =>
    (hd k).integrable_mul (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc)

/-- Choose one compactly supported weak derivative on the half-space.
The global test identity also makes it a representative of the germ at
each point, so the same function works at every order. -/
theorem localize_derivative (hs : HasCompactSupport f) (hr : ∀ p m, Regular i p m f)
    (j : Fin (r+1)) :
    ∃ d : Box r → ℝ, HasCompactSupport d ∧ (∀ p m, Regular i p m d) ∧
      ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ {z | 0 < z i} →
        HasCompactSupport φ → (∫ z, f z * partialR j φ z) = -(∫ z, d z * φ z) := by
  choose d ρ hρ hd he using local_representative hr j
  obtain ⟨s,χ,hχ,hc,hsub,h1⟩ := weights hs ρ hρ
  let D (k : ↥s) := χ k * d k.val
  have hm (k) : MemLp (D k) 2 volume :=
    weighted_memLp (hd k.val) (hχ k) (hc k) (hsub k)
  have hp (φ : Box r → ℝ) (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ {z | 0 < z i})
      (hφc : HasCompactSupport φ) :
      (∫ z, f z * partialR j φ z) = -(∫ z, (∑ k, D k) z * φ z) := by
    rw [split_test χ hχ h1 (localized_memLp hs hr) j hφ hφc,
      sum_pair D hm hφ hφc,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have htest : NearTest i k.val (ρ k.val) (χ k * φ) :=
      ⟨(hχ k).mul hφ,subset_inter (tsupport_mul_subset_left.trans (hsub k))
        (tsupport_mul_subset_right.trans ht),hφc.mul_left⟩
    rw [he k.val _ htest]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [D,Pi.mul_apply]
    ring
  refine ⟨∑ k, D k,compact_sum _ (fun k => (hc k).mul_right),?_,hp⟩
  have hD : MemLp (∑ k, D k) 2 volume := memLp_finsetSum' _ fun k _ => hm k
  intro p m
  have hl : NearL2 p (∑ k, D k) := ⟨1,zero_lt_one,hD.mono_measure Measure.restrict_le_self⟩
  have hder : NearD i p j f (∑ k, D k) := ⟨1,zero_lt_one,
    fun φ hφ => hp φ hφ.1 (hφ.2.1.trans inter_subset_right) hφ.2.2⟩
  exact (hr p (m+1)).derivative hl hder

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
