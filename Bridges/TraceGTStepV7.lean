module
public import Bridges.TraceGTJetsV7
public import Bridges.TraceGTApproxV7
public import Bridges.TraceGTConvexV7
public import Bridges.TraceGTDifferentiateV7
public import Bridges.TraceGTRestrictV7

/-!
# The Dirichlet problem for a tangential derivative

On a smaller ball the derivative again admits smooth Dirichlet
approximants converging in the energy norm. The new L² load includes
the derivatives of the coefficients in the original equation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
open Set Filter MeasureTheory Kahler
open ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

open Divergence _root_.Metric
open scoped InnerProductSpace
variable {r : ℕ} {i : Fin (r+1)} {p : Box r} {R : ℝ}
    {A : Fin (r+1) → Fin (r+1) → Box r → ℝ} {g : Box r → ℝ}
    {v : ℕ → Box r → ℝ} {u : Box r → ℝ} (H : HalfBallProblem i p R A g v u)

local notation "B" => Metric.ball p R
local notation "Q" => Metric.ball p (R/4)
local notation "μB" => volume.restrict (Metric.ball p R)

variable {hP : HalfBallProblem i p R A g v u}
    {q : Fin (r+1) → Lp ℝ 2 (volume.restrict (Metric.ball p R))}
    {w : Fin (r+1) → Fin (r+1) → Lp ℝ 2 (volume.restrict (Metric.ball p R))}

theorem Jets.tangent (J : Jets (r := r) (p := p) (R := R) hP q w) {t : Fin (r+1)} (ht : t ≠ i)
    {d : Lp ℝ 2 μB}
    (hd : ∀ φ, NearTest i p R φ →
      (∫ z in B, g z * partialR t φ z) = -(∫ z in B, d z * φ z)) :
    ∃ y, HalfBallProblem i p (R/4) A
      (differentiatedLoad A t d (fun j => q j) (fun j k => w j k)) y (q t) := by
  have hR : 0 < R/4 := by linarith [hP.radius]
  have hs : R/4 ≤ R := by linarith [hP.radius]
  have hs' : Q ⊆ B := ball_subset_ball hs
  obtain ⟨f,hf⟩ := hP.tangential_approx hP.tangential_estimate ht (J.grad t)
  have hb := (Lp.memLp (q t)).mono_measure (Measure.restrict_mono_set volume hs')
  obtain ⟨y,h₁,h₂,h₃,h₄,h₅⟩ := convex_sequence hb hf
  obtain ⟨L,hL,hE⟩ := hP.elliptic
  have hclosed : closedBall p (R/4) ⊆ closedBall p R := closedBall_subset_closedBall hs
  refine ⟨y,of_limit hR (fun j k => (hP.coeff j k).mono hs')
    (fun z hz => hP.positive z (hclosed hz)) ⟨L,hL,fun z hz => hE z (hclosed hz)⟩
    (hP.differentiatedLoad_memLp t (Lp.memLp d) (fun j => Lp.memLp (q j))
      (fun j k => Lp.memLp (w j k))) h₁ h₂ h₃ h₄ h₅ ?_⟩
  intro φ hφ hφs hc
  have hh : NearTest i p (R/4) φ := ⟨hφ,hφs,hc⟩
  have he := hP.differentiated_equation t (J.first t) J.first J.second
    (d := d) (fun ψ hψ hs' hc' => hd ψ ((show NearTest i p (R/4) ψ from
        ⟨hψ,hs',hc'⟩).mono hs)) φ hφ hφs hc
  have hsub : tsupport (realOp A φ) ⊆ Q := (op_support A φ).trans (hφs.trans inter_subset_left)
  have hz (s : Set (Box r)) (h : Q ⊆ s) :
      (∫ z in s, q t z * realOp A φ z) = ∫ z, q t z * realOp A φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h' => hx (h (hsub h')))
  rwa [hz _ hs',(hh.mono hs).pair,← hz _ (Subset.refl _),← hh.pair] at he

theorem local_load {m : ℕ} (hg : Regular i p (m+1) g) (t : Fin (r+1)) (hr : 0 < R) :
    ∃ S : ℝ, 0 < S ∧ S ≤ R ∧ ∃ d : Lp ℝ 2 (volume.restrict (Metric.ball p S)),
      Regular i p m d ∧ ∀ φ, NearTest i p S φ →
        (∫ z in Metric.ball p S, g z * partialR t φ z) = -(∫ z in Metric.ball p S, d z * φ z) := by
  obtain ⟨f,⟨a,ha,hfa⟩,hf⟩ := hg.2 t
  obtain ⟨b,hb,hfb⟩ := hf.base
  let S := min (min R a) b
  have hS : 0 < S := lt_min (lt_min hr ha) hb
  have hl : S ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hm := hfb.mono_measure (Measure.restrict_mono_set volume
    (ball_subset_ball (show S ≤ b from min_le_right _ _)))
  let d := hm.toLp f
  have he (φ : Box r → ℝ) : (∫ z in Metric.ball p S, f z * φ z) =
      ∫ z in Metric.ball p S, d z * φ z :=
    integral_congr_ae (hm.coeFn_toLp.symm.mul EventuallyEq.rfl)
  refine ⟨S,hS,(min_le_left _ _).trans (min_le_left _ _),d,
    hf.of_eq ⟨S,hS,Lp.memLp _⟩ ⟨S,hS,fun φ hφ => ?_⟩,fun φ hφ => ?_⟩
  · rw [← hφ.pair f,← hφ.pair d,he]
  rw [← he,(hφ.partial t).pair,hφ.pair]
  exact hfa φ (hφ.mono hl)

end DivisorNeighborhoods.Trace.Tensor.HalfBallProblem
