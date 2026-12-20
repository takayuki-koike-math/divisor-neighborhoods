module
public import Bridges.TraceGTMirrorV7

/-!
# The series on the reflected half-space

A dilation by a factor at least one contracts the L² norm of the
zero extension. Sum in L² and take a representative agreeing exactly
with the original function on the positive side.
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
variable {r : ℕ} {i j : Fin (r+1)} {b : ℝ} {f φ : Box r → ℝ}
local notation "U" => (side i)
local notation "basis" => Pi.basisFun ℝ (Fin (r+1))


private theorem pair_full {F : Lp ℝ 2 (volume : Measure (Box r))}
    (he : F =ᵐ[volume] f) (hp : MemLp φ 2 volume) :
    inner ℝ F (hp.toLp _) = ∫ z, f z * φ z := by
  rw [L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [he,hp.coeFn_toLp] with z hz hz'
  rw [hz,hz',Real.inner_apply,mul_comm]

private theorem sq_norm (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,pair_full hf.coeFn_toLp hf]
  simp_rw [sq]

private theorem reflected_le (i : Fin (r+1)) (hb : 1 ≤ b) (hf : MemLp f 2 volume) :
    ‖(reflected_mem i (zero_lt_one.trans_le hb) hf).toLp _‖ ≤ ‖hf.toLp _‖ := by
  have hu : MeasurableSet (side i) := (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  have hd := hf.indicator hu.nullMeasurableSet
  have h := mirror_integral i (zero_lt_one.trans_le hb) hd.integrable_sq
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_norm,sq_norm]
  refine h.le.trans ((mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _)
    (inv_le_one_of_one_le₀ hb)).trans ?_)
  apply integral_mono hd.integrable_sq hf.integrable_sq
  intro z
  change ((side i).indicator f z)^2 ≤ (f z)^2
  by_cases hz : z ∈ side i <;> simp [hz,sq_nonneg]

private theorem reflected_support (i : Fin (r+1)) (hc : HasCompactSupport f) :
    ∃ K : Set (Box r), IsCompact K ∧ tsupport f ⊆ K ∧
      ∀ b : ℝ, 1 ≤ b → ∀ z ∈ side i ∪ Kᶜ, reflected i b f z = 0 := by
  obtain ⟨D,hD⟩ := hc.isBounded.subset_closedBall (0 : Box r)
  refine ⟨_,isCompact_closedBall _ _,hD,fun b hb z hz => ?_⟩
  change (side i).indicator f (mirror i b z) = 0
  rcases hz with hz|hz
  · refine indicator_of_notMem ?_ _
    change ¬0 < (mirror i b z) i
    rw [mirror_apply,ite_eq_left rfl]
    exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hz))
  by_cases hin : mirror i b z ∈ side i
  case neg => exact indicator_of_notMem hin _
  rw [indicator_of_mem hin]
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have ht := hD h
  rw [mem_closedBall,dist_zero_right] at ht
  apply hz
  rw [mem_closedBall,dist_zero_right]
  apply le_trans _ ht
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  apply le_trans _ (norm_le_pi_norm (mirror i b z) j)
  rw [mirror_apply,norm_mul]
  split
  · rw [norm_neg,Real.norm_of_nonneg (by linarith : 0 ≤ b)]
    exact le_mul_of_one_le_left (norm_nonneg _) hb
  simp

local notation "L" => Lp ℝ 2 (volume : Measure (Box r))

private theorem zero_series {E : Set (Box r)} {w : ℕ → L} {F : L}
    (hw : ∀ n, ∀ᵐ z ∂volume, z ∈ E → w n z = 0) (hs : HasSum w F) :
    ∀ᵐ z ∂volume, z ∈ E → F z = 0 := by
  obtain ⟨s,_,h⟩ := (tendstoInMeasure_of_tendsto_Lp hs.tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr hw,ae_all_iff.mpr (fun n =>
    Lp.coeFn_finsetSum (Finset.range (s n)) w)] with z hz hz' he
  intro hE
  apply tendsto_nhds_unique hz
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  change (0 : ℝ) = (∑ k ∈ Finset.range (s n), w k) z
  rw [he n,Finset.sum_apply]
  exact (Finset.sum_eq_zero fun k _ => hz' k hE).symm

theorem reflection_series (i : Fin (r+1)) {b c : ℕ → ℝ} (hb : ∀ k, 1 ≤ b k)
    (hc : Summable c) (hf : MemLp f 2 volume) (hs : HasCompactSupport f) :
    ∃ F : Box r → ℝ, MemLp F 2 volume ∧ HasCompactSupport F ∧ EqOn F f (side i) ∧
      ∀ φ : Box r → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        HasSum (fun k => c k * (∫ z, reflected i (b k) f z * φ z))
          ((∫ z, F z * φ z) - (∫ z in side i, f z * φ z)) := by
  have hm (k) := reflected_mem i (zero_lt_one.trans_le (hb k)) hf
  let w : ℕ → L := fun k => c k • (hm k).toLp _
  have hsum : Summable w := by
    apply Summable.of_norm_bounded (hc.norm.mul_right ‖hf.toLp _‖)
    intro k
    rw [show w k = c k • (hm k).toLp _ from rfl,norm_smul]
    exact mul_le_mul_of_nonneg_left (reflected_le i (hb k) hf) (norm_nonneg _)
  let G := ∑' k, w k
  obtain ⟨K,hK,hsub,hzero⟩ := reflected_support i hs
  let V := side i ∪ Kᶜ
  have he : ∀ᵐ z ∂volume, z ∈ V → G z = 0 := by
    refine zero_series (w := w) ?_ hsum.hasSum
    intro k
    filter_upwards [Lp.coeFn_smul (c k) ((hm k).toLp _),(hm k).coeFn_toLp] with z hz hz'
    intro h
    change (c k • (hm k).toLp _) z = (0 : ℝ)
    rw [hz,Pi.smul_apply,hz',hzero _ (hb k) _ h,smul_zero]
  let g := Vᶜ.indicator (fun z => G z)
  have he' : G =ᵐ[volume] g := by
    filter_upwards [he] with z hz
    by_cases h : z ∈ V
    · simp [g,h,hz h]
    simp [g,h]
  let f₀ := (side i).indicator f
  have hu : MeasurableSet (side i) := (isOpen_lt continuous_const (continuous_apply i)).measurableSet
  have hf₀ : MemLp f₀ 2 volume := hf.indicator hu.nullMeasurableSet
  have hg := (Lp.memLp G).ae_eq he'
  refine ⟨g + f₀,hg.add hf₀,HasCompactSupport.intro' hK hK.isClosed ?_,?_,?_⟩
  · intro z hz
    have h : z ∈ V := Or.inr hz
    have hz' := image_eq_zero_of_notMem_tsupport (f := f) (x := z) fun h => hz (hsub h)
    by_cases h' : z ∈ side i <;> simp [g,h,f₀,h',hz']
  · intro z hz
    have h : z ∈ V := Or.inl hz
    simp [g,f₀,h,hz]
  intro ψ hψ hp
  have ht : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hp
  have hpair : ((∫ z, (g + f₀) z * ψ z) - (∫ z in side i, f z * ψ z)) =
      inner ℝ G (ht.toLp _) := by
    have he₀ : (∫ z, f₀ z * ψ z) = ∫ z in side i, f z * ψ z := by
      rw [← integral_indicator hu]
      apply MeasureTheory.integral_congr_ae
      exact Eventually.of_forall fun z => by by_cases h : z ∈ side i <;> simp [f₀,h]
    simp only [Pi.add_apply,add_mul]
    have h₁ : Integrable (fun z => g z * ψ z) volume := hg.integrable_mul ht
    have h₂ : Integrable (fun z => f₀ z * ψ z) volume := hf₀.integrable_mul ht
    rw [integral_add h₁ h₂,he₀,add_sub_cancel_right,
      pair_full he' ht]
  rw [hpair]
  have ht' : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, w k) atTop (𝓝 G) := hsum.hasSum
  refine (ht'.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ht.toLp _))).congr'
    (Eventually.of_forall fun s => ?_)
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [show w k = c k • (hm k).toLp _ from rfl,real_inner_smul_left,pair_full (hm k).coeFn_toLp ht]

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
