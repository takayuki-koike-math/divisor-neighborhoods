module

public import Bridges.TraceGTWeakV7
public import Bridges.TraceGTTangentialV7

/-!
# L² limits at a fixed tangential displacement

Take the weak limit in the test equation first. The simultaneous limit
of the same pairings then allows a test and solution with equal indices.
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


/-- Convergence of the specified representatives in the indicated L² space. -/
def StrongLimit (μ : Measure (Box r)) (f : ℕ → Box r → ℝ) : Prop :=
  ∃ (s : ℕ → Lp ℝ 2 μ) (b : Lp ℝ 2 μ), (∀ a, s a =ᵐ[μ] f a) ∧ Tendsto s atTop (𝓝 b)

namespace StrongLimit
variable {μ ν : Measure (Box r)} {f q : ℕ → Box r → ℝ}

theorem congr (hf : StrongLimit μ f) (he : ∀ a, f a =ᵐ[μ] q a) : StrongLimit μ q := by
  obtain ⟨s,b,hs,hb⟩ := hf
  exact ⟨s,b,fun a => (hs a).trans (he a),hb⟩

theorem add (hf : StrongLimit μ f) (hq : StrongLimit μ q) :
    StrongLimit μ (fun a z => f a z + q a z) := by
  obtain ⟨s,b,hs,hb⟩ := hf
  obtain ⟨t,c,ht,hc⟩ := hq
  refine ⟨fun a => s a + t a,b+c,fun a => ?_,hb.add hc⟩
  filter_upwards [hs a,ht a,Lp.coeFn_add (s a) (t a)] with z hx hy hz
  simp only [hz,Pi.add_apply,hx,hy]

theorem sub (hf : StrongLimit μ f) (hq : StrongLimit μ q) :
    StrongLimit μ (fun a z => f a z - q a z) := by
  obtain ⟨s,b,hs,hb⟩ := hf
  obtain ⟨t,c,ht,hc⟩ := hq
  refine ⟨fun a => s a - t a,b-c,fun a => ?_,hb.sub hc⟩
  filter_upwards [hs a,ht a,Lp.coeFn_sub (s a) (t a)] with z hx hy hz
  simp only [hz,Pi.sub_apply,hx,hy]

theorem sum {ι : Type} [Fintype ι] {x : ι → ℕ → Box r → ℝ}
    (hx : ∀ j, StrongLimit μ (x j)) :
    StrongLimit μ (fun a z => ∑ j, x j a z) := by
  unfold StrongLimit at hx
  choose s b hs hb using hx
  refine ⟨fun a => ∑ j, s j a,∑ j, b j,fun a => ?_,tendsto_finsetSum _ fun j _ => hb j⟩
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => s j a),
    ae_all_iff.mpr (fun j => hs j a)] with z hz h
  rw [hz,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h j

theorem mono (hf : StrongLimit μ f) (hm : ν ≤ μ) : StrongLimit ν f := by
  obtain ⟨s,b,hs,hb⟩ := hf
  let T := fun x : Lp ℝ 2 μ => ((Lp.memLp x).mono_measure hm).toLp _
  have he (x : Lp ℝ 2 μ) : ⇑(T x) =ᵐ[ν] x := ((Lp.memLp x).mono_measure hm).coeFn_toLp
  refine ⟨fun a => T (s a),T b,fun a => (he _).trans (ae_mono hm (hs a)),?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp hb)
  intro a
  have eq : ⇑(T (s a) - T b) =ᵐ[ν] ⇑(s a - b) := by
    filter_upwards [Lp.coeFn_sub (T (s a)) (T b),he (s a),he b,
      ae_mono hm (Lp.coeFn_sub (s a) b)] with z hz hx hy hw
    simp only [hz,hw,Pi.sub_apply,hx,hy]
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae eq]
  exact ENNReal.toReal_mono (Lp.memLp (s a - b)).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hm)

theorem translate (hf : StrongLimit μ f) (h : Box r)
    (hm : MeasurePreserving (fun z => z + h) ν μ) :
    StrongLimit ν (fun a z => f a (z+h)) := by
  obtain ⟨s,b,hs,hb⟩ := hf
  let L := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ hm
  refine ⟨fun a => L (s a),L b,fun a => ?_,(L.continuous.tendsto _).comp hb⟩
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans (hm.quasiMeasurePreserving.ae (hs a))

local notation "μB" => volume.restrict (Metric.ball p R)

theorem mul (hf : StrongLimit μB f) {w : Box r → ℝ}
    (hw : ContinuousOn w (closedBall p R)) :
    StrongLimit μB (fun a z => w z * f a z) := by
  obtain ⟨s,b,hs,hb⟩ := hf
  obtain ⟨M,hM⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hw
  have ha : AEStronglyMeasurable w μB := (hw.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have le (x : Lp ℝ 2 μB) : ∀ᵐ z ∂μB, ‖w z * x z‖ ≤ M * ‖x z‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z (ball_subset_closedBall hz)) (norm_nonneg _)
  have hm (x : Lp ℝ 2 μB) : MemLp (fun z => w z * x z) 2 μB :=
    (Lp.memLp x).of_le_mul (ha.mul (Lp.memLp x).aestronglyMeasurable) (le x)
  let T := fun x : Lp ℝ 2 μB => (hm x).toLp _
  have he (x : Lp ℝ 2 μB) : ⇑(T x) =ᵐ[μB] fun z => w z * x z := (hm x).coeFn_toLp
  refine ⟨fun a => T (s a),T b,fun a => ?_,?_⟩
  · filter_upwards [he (s a),hs a] with z hz hz'
    rw [hz,hz']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hb).const_mul M
  rw [mul_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro a
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (T (s a)) (T b),he (s a),he b,
    Lp.coeFn_sub (s a) b,le (s a-b)] with z hz hx hy hw' hl
  rw [hz,Pi.sub_apply,hx,hy,← mul_sub]
  rw [hw',Pi.sub_apply] at hl ⊢
  exact hl

theorem pair (hf : StrongLimit μ f) (hq : StrongLimit μ q) :
    ∃ L : ℝ, Tendsto (fun n : ℕ × ℕ => ∫ z, f n.1 z * q n.2 z ∂μ) atTop (𝓝 L) := by
  obtain ⟨s,b,hs,hb⟩ := hf
  obtain ⟨t,c,ht,hc⟩ := hq
  refine ⟨⟪b,c⟫_ℝ,?_⟩
  rw [← prod_atTop_atTop_eq]
  apply ((hb.comp tendsto_fst).inner (𝕜 := ℝ) (hc.comp tendsto_snd)).congr'
  refine Eventually.of_forall fun a => ?_
  simp only [Function.comp_apply,L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hs a.1,ht a.2] with z hx hy
  rw [Real.inner_apply,hx,hy,mul_comm]

theorem integrable (hf : StrongLimit μ f) (hq : StrongLimit μ q) (a b : ℕ) :
    Integrable (fun z => f a z * q b z) μ := by
  obtain ⟨s,_,hs,_⟩ := hf
  obtain ⟨t,_,ht,_⟩ := hq
  exact ((Lp.memLp _).ae_eq (hs a)).integrable_mul ((Lp.memLp _).ae_eq (ht b))

end StrongLimit

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
