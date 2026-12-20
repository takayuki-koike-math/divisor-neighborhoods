module

public import Bridges.TraceGTLimitsV7

/-!
# Convergence of translated fluxes on a smaller ball

Fix a small displacement. Translation and restriction preserve convergence
in L², and the coefficients are bounded on the compact sets of evaluation.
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


local notation "B" => Metric.ball p R
local notation "M" => Metric.ball p (R/2)
local notation "μM" => volume.restrict (Metric.ball p (R/2))

variable {h : Box r}

theorem translated_inside (hh : ‖h‖ < R/4) {z : Box r} (hz : z ∈ closedBall p (R/2)) :
    z+h ∈ B := by
  rw [mem_ball]
  rw [mem_closedBall] at hz
  have hd : dist (z+h) z = ‖h‖ := by simp [dist_eq_norm]
  linarith [dist_triangle (z+h) z p,norm_nonneg h]

theorem StrongLimit.on_shift {f : ℕ → Box r → ℝ}
    (hf : StrongLimit (volume.restrict B) f) (hh : ‖h‖ < R/4) :
    StrongLimit μM (fun a z => f a (z+h)) := by
  let T := fun z : Box r => z + h
  have ht : M ⊆ T ⁻¹' B := fun _ hz => translated_inside hh (ball_subset_closedBall hz)
  exact (hf.translate h ((measurePreserving_add_right volume h).restrict_preimage
    measurableSet_ball)).mono (Measure.restrict_mono ht le_rfl)

theorem StrongLimit.on_forward {f : ℕ → Box r → ℝ}
    (hf : StrongLimit (volume.restrict B) f) (hh : ‖h‖ < R/4) :
    StrongLimit μM (fun a => forward h (f a)) := by
  have hs : M ⊆ B := ball_subset_ball (by linarith [norm_nonneg h] : R/2 ≤ R)
  have hu := (hf.on_shift hh).sub (hf.mono (Measure.restrict_mono hs le_rfl))
  exact (hu.mul (continuousOn_const (c := ‖h‖⁻¹))).congr fun a =>
    Eventually.of_forall fun z => (div_eq_inv_mul _ _).symm

include H

theorem scalar_strong : StrongLimit (volume.restrict B) v := by
  obtain ⟨b,_,hb⟩ := H.scalar_limit
  exact ⟨_,b,fun a => (H.memLp a).coeFn_toLp,hb⟩

theorem partial_strong (j : Fin (r+1)) :
    StrongLimit (volume.restrict B) (fun a => partialR j (v a)) := by
  obtain ⟨b,_,hb⟩ := H.partial_limit j
  exact ⟨_,b,fun a => (H.partial_memLp j a).coeFn_toLp,hb⟩

theorem flux_strong (hh : ‖h‖ < R/4) (k : Fin (r+1)) :
    StrongLimit μM (fun a => forward h (fun z => ∑ j, A j k z * partialR j (v a) z)) := by
  have hsub : closedBall p (R/2) ⊆ B :=
    closedBall_subset_ball (by linarith [H.radius])
  have hone (j : Fin (r+1)) : StrongLimit μM
      (fun a z => A j k (z+h) * partialR j (v a) (z+h)) :=
    ((H.partial_strong j).on_shift hh).mul
      ((H.coeff j k).continuousOn.comp (continuous_id.add continuous_const).continuousOn
        (fun _ hz => translated_inside hh hz))
  have htwo (j : Fin (r+1)) : StrongLimit μM
      (fun a z => A j k z * partialR j (v a) z) :=
    ((H.partial_strong j).mono (Measure.restrict_mono
      (ball_subset_closedBall.trans hsub) le_rfl)).mul ((H.coeff j k).continuousOn.mono hsub)
  have hu := (StrongLimit.sum hone).sub (StrongLimit.sum htwo)
  exact (hu.mul (continuousOn_const (c := ‖h‖⁻¹))).congr fun a =>
    Eventually.of_forall fun z => (div_eq_inv_mul _ _).symm

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
