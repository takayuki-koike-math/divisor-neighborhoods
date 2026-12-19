module

public import Bridges.TraceV7
public import DivisorNeighborhoods.Trace

/-!
# The metric correction and the equality case of Theorem 1.1

Reference.curvature uses the normalization iΘ/(2π). Thus (2.10) in
these coordinates subtracts ddᶜ f from the initial curvature.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Hypersurface Defining Atlas.Pure LeviLeaf
open Kahler Exterior Coefficients Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {X : Type} [TopologicalSpace X]
    {J : Type} {W : J → Set X} {Y : Set X}

private theorem ddc_difference {u v : H n → ℝ} {z : H n}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    Connection.ddc (u - v) z = Connection.ddc u z - Connection.ddc v z := by
  have hd : fderiv ℝ (u - v) =ᶠ[𝓝 z] (fderiv ℝ u - fderiv ℝ v) := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with p hp hq
    exact fderiv_sub (hp.differentiableAt (by simp)) (hq.differentiableAt (by simp))
  apply ext₂
  intro a b
  rw [ContinuousAlternatingMap.sub_apply,ddc_eval (f := u - v) (hu.sub hv),ddc_eval hu,ddc_eval hv,
    hd.fderiv_eq, fderiv_sub ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      ((hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
  simp only [sub_apply]
  push_cast
  ring

section Metric
variable [ChartedSpace (H n) X]
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    (cover : ∀ x : X, ∃ i, x ∈ W i) (g : Reference L)
    {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)

/-- The metric h = exp(f) h₀ of (2.10), on the original holomorphic frames. -/
def correctedMetric (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f) : Reference L :=
  g.rescale (Real.exp ∘ f) (Real.contDiff_exp.contMDiff.comp hf) (fun _ => Real.exp_pos _)

/-- First equality of (2.10), including points on the support. -/
theorem corrected_curvature (x : X) :
    (correctedMetric g hf).curvature cover x =
    g.curvature cover x - levi (H n) f x := by
  let e := chartAt (H n) x
  let i := (cover x).choose
  have hx : x ∈ W i := (cover x).choose_spec
  have hxe : x ∈ e.source := mem_chart_source _ _
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hxe] using (e.symm.continuousAt (e.map_source hxe)).tendsto
  have he : localFn (H n) ((correctedMetric g hf).frameWeight i) x =ᶠ[𝓝 (e x)]
      localFn (H n) (g.frameWeight i) x - localFn (H n) f x := by
    filter_upwards [ht.eventually ((L.isOpen i).eventually_mem hx)] with z hz
    change -Real.log (Real.exp (f (e.symm z)) * g.r i (e.symm z)) =
      -Real.log (g.r i (e.symm z)) - f (e.symm z)
    rw [Real.log_mul (Real.exp_pos _).ne' (g.pos i _ hz).ne',Real.log_exp]
    ring
  exact (Connection.ddc_congr he).trans
    (ddc_difference (g.frameWeight_smooth hx).two ((Coordinates.smooth_pull (hf x)).of_le (by simp)))

end Metric

open scoped InnerProductSpace
variable {E F G ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [AddCommGroup G] [Module ℝ G] [Fintype ι]

variable {Energy : ι → Type*} [∀ j, NormedAddCommGroup (Energy j)]
    [∀ j, InnerProductSpace ℝ (Energy j)]

/-- Apply (2.11) to the given Poisson solution. When q vanishes, its
own Hessian gives the required correction. -/
private theorem energy_zero (T : E →ₗ[ℝ] F) (A Z : E) (q : ℝ)
    (hq : square T A = (2 * Real.pi) ^ 2 * q)
    (hm : mixed T A Z = 0) (hlap : (4 * Real.pi) • T Z = (2 : ℝ) • T A)
    (hpos : 0 ≤ square T Z) :
    q ≤ 0 ∧ (q = 0 ↔ A = (2 * Real.pi) • Z) := by
  have he := energy_identity T A Z q hq hm hlap
  have hd : 0 < (2 * Real.pi) ^ 2 := pow_pos (mul_pos zero_lt_two Real.pi_pos) _
  have hc := div_nonneg (sq_nonneg ‖A - (2 * Real.pi) • Z‖) hd.le
  refine ⟨by linarith,?_,?_⟩
  · intro hz
    have hv : ‖A - (2 * Real.pi) • Z‖ ^ 2 / (2 * Real.pi) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hv).resolve_right hd.ne')))
  · intro hz
    have hv : mixed T A A = 0 := by
      calc
        _ = mixed T A ((2 * Real.pi) • Z) := congrArg (mixed T A) hz
        _ = (2 * Real.pi) * mixed T A Z := by
          simp only [mixed,map_smul,real_inner_smul_right,mul_sub]
        _ = 0 := by rw [hm,mul_zero]
    simp only [mixed,real_inner_self_eq_norm_sq] at hv
    exact (mul_eq_zero.mp (hq.symm.trans hv)).resolve_left hd.ne'

variable [T2Space X] [SigmaCompactSpace X] {A : Atlas X} (h : A.Pure n)

/-- From the local Dirichlet data, (2.9) and the Poisson equation
to the sign of the intersection number and the Levi-flat basis.
S represents smooth square-integrable forms in the chosen coordinates,
with an injective inclusion into the Hilbert space of L² forms. -/
theorem basis_of_dirichlet_exhaustions [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    (hk : IsCompact Y) (hy : IsConnected Y)
    (cover : ∀ x : X, ∃ i, x ∈ W i)
    (S : Submodule ℝ (X → Piece (H n) 2)) (inclusion : S →ₗ[ℝ] E)
    (hinj : Function.Injective inclusion) (T : E →ₗ[ℝ] F) (q : ℝ) :
    letI := h.charted
    ∀ {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
      (_D : Equations Y L) (g : Reference L)
      (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
      (hA : g.curvature cover ∈ S) (hZ : levi (H n) f ∈ S),
    let C := (2 * Real.pi) • inclusion ⟨g.curvature cover,hA⟩
    let Z := inclusion ⟨levi (H n) f,hZ⟩
    square T C = (2 * Real.pi) ^ 2 * q →
    mixed T C Z = 0 →
    (4 * Real.pi) • T Z = (2 : ℝ) • T C →
    ∀ (B : ι → E →ₗ[ℝ] E) (P : ι → F →ₗ[ℝ] F),
    (∀ j x y, ⟪B j x,y⟫_ℝ = ⟪x,B j y⟫_ℝ) →
    (∀ j x y, ⟪P j x,y⟫_ℝ = ⟪x,P j y⟫_ℝ) →
    (∀ x, ∑ j, B j (B j x) = x) → (∀ x, ∑ j, P j (P j x) = x) →
    ∀ (δ : ι → G) (R : G →ₗ[ℝ] ℝ), (∑ j, δ j) = 0 →
    (∀ j, DirichletExhaustion (Energy j) T (B j) (P j) Z (R (δ j))) →
    q ≤ 0 ∧
      (q = 0 ↔ ∀ x, (correctedMetric g hf).curvature cover x = 0) ∧
      (q = 0 → (𝓝ˢ Y).HasBasis (fun U : Set X => IsOpen U ∧ IsConnected U ∧ Y ⊆ U ∧
        IsCompact (closure U) ∧ IsCompact (frontier U) ∧
        SmoothHypersurface A (frontier U) ∧ LeviLeaf.Flat A (frontier U)) id) := by
  let := h.charted
  intro L D g f hf hA hZ C Z hq hm hlap B P hBs hPs hB hP δ R hδ ex
  have hpos := hessian_nonneg_of_dirichlet_exhaustions T Z B P hBs hPs hB hP δ R hδ ex
  obtain ⟨hs,he⟩ := energy_zero T C Z q hq hm hlap hpos
  have hzero : q = 0 ↔ ∀ x, (correctedMetric g hf).curvature cover x = 0 := by
    simp only [corrected_curvature,sub_eq_zero]
    rw [he]
    have hn : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
    constructor
    · intro hc x
      have heq : (⟨g.curvature cover,hA⟩ : S) = ⟨levi (H n) f,hZ⟩ :=
        hinj (smul_right_injective E hn hc)
      exact congrFun (congrArg Subtype.val heq) x
    · intro hc
      exact congrArg (fun a : S => (2 * Real.pi) • inclusion a)
        (show (⟨g.curvature cover,hA⟩ : S) = ⟨levi (H n) f,hZ⟩ from Subtype.ext (funext hc))
  exact ⟨hs,hzero,fun hz => levi_flat_basis h hk hy cover D (correctedMetric g hf)
    (hzero.mp hz)⟩

end DivisorNeighborhoods.Trace
