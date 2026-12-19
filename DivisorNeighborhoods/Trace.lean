module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The trace argument in Section 2 of Koike–Takakura, v7

In the application, `E` consists of square-integrable real (1,1)-forms, `F`
consists of square-integrable real functions, and `T` is contraction with ω.
The normalization is that of (2.1), (2.2), and (2.8)–(2.11).

The smooth Stokes identities, boundary Levi positivity, geometric
exhaustion data, identification by distributional tests and (2.9)
remain inputs. The Dirichlet construction derives the convergence of the
solutions, traces and a subsequence of Hessians. The equality conclusion
here is vanishing of a curvature representative. Bridges.TraceV7 treats
the Levi-flat boundary levels on the manifold.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace DivisorNeighborhoods.Trace

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered distinct pairs of eigenvalues in the coefficient of
`A ∧ A ∧ ω^(n-2)/(n-2)!` relative to `ω^n/n!`. -/
def wedgeCoefficient (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else x i * x j

/-- Equation (2.2) in a unitary frame diagonalizing the form. -/
theorem wedgeCoefficient_eq (x : ι → ℝ) :
    wedgeCoefficient x = (∑ i, x i) ^ 2 - ∑ i, x i ^ 2 := by
  unfold wedgeCoefficient
  rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  calc
    _ = ∑ j, (x i * x j - if i = j then x i ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [sq]
      · simp [h]
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- A primitive diagonal form has nonpositive square, as in (2.10)–(2.11). -/
theorem wedgeCoefficient_of_trace_zero (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    wedgeCoefficient x = -(∑ i, x i ^ 2) := by
  simp [wedgeCoefficient_eq, hx]

end Diagonal

section Dirichlet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Riesz step of Lemma 2.1. The gradient inner product is used on
`W^{1,2}_0`. Poincaré's inequality supplies completeness and continuity
of the load. -/
theorem weak_dirichlet [CompleteSpace V] (load : V →L[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, ⟪u, v⟫_ℝ = -load v := by
  let e := InnerProductSpace.toDual ℝ V
  refine ⟨e.symm (-load), ?_, ?_⟩
  · intro v
    change e (e.symm (-load)) v = (-load) v
    rw [e.apply_symm_apply]
  · intro w hw
    apply e.injective
    rw [e.apply_symm_apply]
    ext v
    exact hw v

/-- In Lemma 2.3 the zero extensions from the exhausting domains only
need to approximate the given right-hand side, supported in the local
open set. The ambient L² space can be that of the whole domain Ω. -/
theorem dirichlet_convergence_of_mem_closure (S : ℕ → Submodule ℝ V) (hS : Monotone S)
    (u : V) (hu : u ∈ closure (⋃ k, (S k : Set V))) (v : ℕ → V)
    (hmem : ∀ k, v k ∈ S k)
    (hweak : ∀ k, ∀ z ∈ S k, ⟪u, z⟫_ℝ = ⟪v k, z⟫_ℝ) :
    Tendsto v atTop (𝓝 u) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨w, hdist, hw⟩ := mem_closure_iff.mp hu (Metric.ball u ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  rw [Metric.mem_ball, dist_comm] at hdist
  obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hw
  refine ⟨k, fun n hn => ?_⟩
  have horth : ⟪u - v n, v n - w⟫_ℝ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact hweak n _ ((S n).sub_mem (hmem n) (hS hn hwk))
  have hpyth : ‖u - w‖ ^ 2 = ‖u - v n‖ ^ 2 + ‖v n - w‖ ^ 2 := by
    calc
      _ = ‖(u - v n) + (v n - w)‖ ^ 2 := by rw [sub_add_sub_cancel]
      _ = _ := by rw [norm_add_sq_real, horth]; ring
  rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hdist
  nlinarith [sq_nonneg ‖v n - w‖, norm_nonneg (u - w)]

/-- Equation (2.6). On nested subspaces with dense union, solutions of the
restricted variational equations converge in the energy norm. -/
theorem dirichlet_convergence (S : ℕ → Submodule ℝ V) (hS : Monotone S)
    (hdense : Dense (⋃ k, (S k : Set V))) (u : V) (v : ℕ → V)
    (hmem : ∀ k, v k ∈ S k)
    (hweak : ∀ k, ∀ z ∈ S k, ⟪u, z⟫_ℝ = ⟪v k, z⟫_ℝ) :
    Tendsto v atTop (𝓝 u) :=
  dirichlet_convergence_of_mem_closure S hS u (hdense u) v hmem hweak

end Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The integral of the wedge square, using (2.2) in L². -/
def square (T : E →ₗ[ℝ] F) (A : E) : ℝ := ‖T A‖ ^ 2 - ‖A‖ ^ 2

/-- The corresponding mixed wedge pairing, used in (2.9). -/
def mixed (T : E →ₗ[ℝ] F) (A H : E) : ℝ :=
  ⟪T A, T H⟫_ℝ - ⟪A, H⟫_ℝ

/-- Estimate (2.4) from the smooth Stokes formula and a nonnegative
boundary integral. Here `H` is the complex Hessian and `lap` the Laplacian. -/
theorem smooth_estimate (T : E →ₗ[ℝ] F) (H : E) (lap : F)
    (htrace : lap = (4 * Real.pi) • T H) (boundary : ℝ)
    (hstokes : square T H = boundary) (hboundary : 0 ≤ boundary) :
    ‖H‖ ^ 2 ≤ ‖lap‖ ^ 2 / (4 * Real.pi) ^ 2 := by
  rw [htrace, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_cancel_left₀]
  · unfold square at hstokes
    linarith
  · exact pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)

omit [InnerProductSpace ℝ F] in
/-- The limiting argument of (2.7) in the form needed for (2.5).
`A k` and `t k` are weighted Hessians and weighted traces.
Testing weak convergence against the limiting Hessian gives the supporting
affine lower bound for the squared norm. No strong Hessian convergence is used. -/
theorem local_hessian_limit (A : ℕ → E) (t : ℕ → F) (b : ℕ → ℝ)
    (H : E) (τ : F) (B : ℝ)
    (hA : ∀ z : E, Tendsto (fun k => ⟪A k, z⟫_ℝ) atTop (𝓝 ⟪H, z⟫_ℝ))
    (ht : Tendsto t atTop (𝓝 τ)) (hb : Tendsto b atTop (𝓝 B))
    (hbound : ∀ k, b k ≤ ‖t k‖ ^ 2 - ‖A k‖ ^ 2) :
    B ≤ ‖τ‖ ^ 2 - ‖H‖ ^ 2 := by
  have hlim : Tendsto (fun k => ‖t k‖ ^ 2 - (2 * ⟪A k, H⟫_ℝ - ‖H‖ ^ 2))
      atTop (𝓝 (‖τ‖ ^ 2 - (2 * ⟪H, H⟫_ℝ - ‖H‖ ^ 2))) :=
    (ht.norm.pow 2).sub (((hA H).const_mul 2).sub tendsto_const_nhds)
  have h : B ≤ ‖τ‖ ^ 2 - (2 * ⟪H, H⟫_ℝ - ‖H‖ ^ 2) := by
    apply le_of_tendsto_of_tendsto' hb hlim
    intro k
    have hs := sq_nonneg ‖A k - H‖
    rw [norm_sub_sq_real] at hs
    linarith [hbound k]
  rw [real_inner_self_eq_norm_sq] at h
  linarith

section Partition

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Module ℝ G]

/-- Lemma 2.2 from the estimates on the local smooth exhaustions in Lemma 2.3.
`W` and `P` stand for multiplication by the square roots of partition weights.
`δ j` stands for the Hessian of a cutoff, and `R` acts on these by the integral
against the fixed differential of the Dirichlet solution. -/
theorem hessian_nonneg (T : E →ₗ[ℝ] F) (H : E)
    (W : ι → E →ₗ[ℝ] E) (P : ι → F →ₗ[ℝ] F)
    (hW : ∀ z, ∑ j, ‖W j z‖ ^ 2 = ‖z‖ ^ 2)
    (hP : ∀ z, ∑ j, ‖P j z‖ ^ 2 = ‖z‖ ^ 2)
    (δ : ι → G) (R : G →ₗ[ℝ] ℝ) (hδ : ∑ j, δ j = 0)
    (A : ι → ℕ → E) (t : ι → ℕ → F) (b : ι → ℕ → ℝ)
    (hA : ∀ j z, Tendsto (fun k => ⟪A j k, z⟫_ℝ) atTop (𝓝 ⟪W j H, z⟫_ℝ))
    (ht : ∀ j, Tendsto (t j) atTop (𝓝 (P j (T H))))
    (hb : ∀ j, Tendsto (b j) atTop (𝓝 (-R (δ j))))
    (hbound : ∀ j k, b j k ≤ ‖t j k‖ ^ 2 - ‖A j k‖ ^ 2) :
    0 ≤ square T H := by
  have hlocal (j : ι) : -R (δ j) ≤ ‖P j (T H)‖ ^ 2 - ‖W j H‖ ^ 2 :=
    local_hessian_limit _ _ _ _ _ _ (hA j) (ht j) (hb j) (hbound j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlocal j)
  rw [Finset.sum_neg_distrib, ← map_sum, hδ, map_zero, neg_zero,
      Finset.sum_sub_distrib, hP, hW] at hsum
  exact hsum

end Partition

section Correction

/-- With (2.1), the prescribed Poisson equation kills the curvature trace
after changing the metric. This is the second part of (2.10). -/
theorem corrected_trace (T : E →ₗ[ℝ] F) (A H : E)
    (hlap : (4 * Real.pi) • T H = (2 : ℝ) • T A) :
    T (A - (2 * Real.pi) • H) = 0 := by
  rw [map_sub, map_smul, sub_eq_zero]
  have h := congrArg (fun z : F => (2 : ℝ)⁻¹ • z) hlap
  rw [smul_smul, show (2 : ℝ)⁻¹ * (4 * Real.pi) = 2 * Real.pi by ring,
      inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  exact h.symm

/-- Polarization of (2.2), before using either equality in (2.9). -/
theorem square_sub_smul (T : E →ₗ[ℝ] F) (A H : E) (r : ℝ) :
    square T (A - r • H) =
      square T A - 2 * r * mixed T A H + r ^ 2 * square T H := by
  simp only [square, mixed, map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Equation (2.11), with `A = iΘ₀`, `H = ddᶜ f`, and `q = qω(D)`. The inputs
are the two integration-by-parts formulas in (2.9) and the Poisson equation. -/
theorem energy_identity (T : E →ₗ[ℝ] F) (A H : E) (q : ℝ)
    (hq : square T A = (2 * Real.pi) ^ 2 * q)
    (hmixed : mixed T A H = 0)
    (hlap : (4 * Real.pi) • T H = (2 : ℝ) • T A) :
    -q = ‖A - (2 * Real.pi) • H‖ ^ 2 / (2 * Real.pi) ^ 2 + square T H := by
  have he := square_sub_smul T A H (2 * Real.pi)
  rw [hq, hmixed, mul_zero, sub_zero] at he
  have hneg : square T (A - (2 * Real.pi) • H) = -‖A - (2 * Real.pi) • H‖ ^ 2 := by
    simp [square, corrected_trace T A H hlap]
  rw [hneg] at he
  have hd : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [← sub_eq_iff_eq_add, eq_div_iff hd]
  linarith

/-- The sign and equality conclusion of Theorem 1.1 in the curvature model.
The subspace `D` consists of allowable Hessians. Its elements are tested
against the initial curvature, as in the second formula of (2.9). -/
theorem intersection_and_flatness (T : E →ₗ[ℝ] F) (A H : E) (q : ℝ)
    (D : Submodule ℝ E) (hH : H ∈ D)
    (hq : square T A = (2 * Real.pi) ^ 2 * q)
    (hmixed : ∀ Z ∈ D, mixed T A Z = 0)
    (hlap : (4 * Real.pi) • T H = (2 : ℝ) • T A)
    (hpos : 0 ≤ square T H) :
    q ≤ 0 ∧ (q = 0 ↔ ∃ Z ∈ D, A - (2 * Real.pi) • Z = 0) := by
  have he := energy_identity T A H q hq (hmixed H hH) hlap
  have hd : 0 < (2 * Real.pi) ^ 2 := pow_pos (mul_pos zero_lt_two Real.pi_pos) _
  have hc := div_nonneg (sq_nonneg ‖A - (2 * Real.pi) • H‖) hd.le
  refine ⟨by linarith, ?_, ?_⟩
  · intro hz
    refine ⟨H, hH, ?_⟩
    have hv : ‖A - (2 * Real.pi) • H‖ ^ 2 / (2 * Real.pi) ^ 2 = 0 := by linarith
    have hsq := (div_eq_zero_iff.mp hv).resolve_right hd.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨Z, hZ, hz⟩
    have hA : A ∈ D := (sub_eq_zero.mp hz).symm ▸ D.smul_mem (2 * Real.pi) hZ
    have h := hmixed A hA
    simp only [mixed, real_inner_self_eq_norm_sq] at h
    change square T A = 0 at h
    exact (mul_eq_zero.mp (hq.symm.trans h)).resolve_left hd.ne'

end Correction

section Assembly

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] [Module ℝ G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Multiplication by a family of real square roots of partition weights
splits the squared L² norm. We use self-adjointness and the identity
obtained by summing the squares of the multiplication operators. -/
theorem partition_norm_sq (W : ι → E →ₗ[ℝ] E)
    (hsymm : ∀ j x y, ⟪W j x, y⟫_ℝ = ⟪x, W j y⟫_ℝ)
    (hpart : ∀ x, ∑ j, W j (W j x) = x) (x : E) :
    ∑ j, ‖W j x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, hsymm]
  rw [← inner_sum, hpart]

/-- Local inputs from the approximating smooth domains of Lemma 2.3.
`error` is the continuous quadratic integral involving the derivative of the
solution and the cutoff Hessian. `boundary` is the weighted Levi integral.
`V` is the Dirichlet space, with the energy norm, of the local open set. -/
structure SmoothExhaustion (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : E) (τ : F) (B : ℝ) where
  S : ℕ → Submodule ℝ V
  nested : Monotone S
  dense : Dense (⋃ k, (S k : Set V))
  u : V
  v : ℕ → V
  mem : ∀ k, v k ∈ S k
  weak : ∀ k, ∀ z ∈ S k, ⟪u, z⟫_ℝ = ⟪v k, z⟫_ℝ
  error : V → ℝ
  continuous_error : Continuous error
  error_at_u : error u = B
  A : ℕ → E
  t : ℕ → F
  weak_hessian : ∀ z, Tendsto (fun k => ⟪A k, z⟫_ℝ) atTop (𝓝 ⟪H, z⟫_ℝ)
  strong_trace : Tendsto t atTop (𝓝 τ)
  boundary : ℕ → ℝ
  levi : ∀ k, 0 ≤ boundary k
  stokes : ∀ k, ‖t k‖ ^ 2 - ‖A k‖ ^ 2 = boundary k - error (v k)

-- Each open set in Lemma 2.3 has its own space of test gradients.
variable {Energy : ι → Type*} [∀ j, NormedAddCommGroup (Energy j)]
    [∀ j, InnerProductSpace ℝ (Energy j)]

/-- Lemma 2.2 after the limits in the local exhaustion have been identified. -/
theorem hessian_nonneg_of_local_exhaustions (T : E →ₗ[ℝ] F) (H : E)
    (W : ι → E →ₗ[ℝ] E) (P : ι → F →ₗ[ℝ] F)
    (hWs : ∀ j x y, ⟪W j x, y⟫_ℝ = ⟪x, W j y⟫_ℝ)
    (hPs : ∀ j x y, ⟪P j x, y⟫_ℝ = ⟪x, P j y⟫_ℝ)
    (hW : ∀ x, ∑ j, W j (W j x) = x)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (δ : ι → G) (R : G →ₗ[ℝ] ℝ) (hδ : ∑ j, δ j = 0)
    (ex : ∀ j, SmoothExhaustion (Energy j) (W j H) (P j (T H)) (R (δ j))) :
    0 ≤ square T H := by
  refine hessian_nonneg T H W P (partition_norm_sq W hWs hW)
    (partition_norm_sq P hPs hP) δ R hδ (fun j => (ex j).A) (fun j => (ex j).t)
    (fun j k => -(ex j).error ((ex j).v k)) (fun j => (ex j).weak_hessian)
    (fun j => (ex j).strong_trace) ?_ ?_
  · intro j
    let e := ex j
    have hv := dirichlet_convergence e.S e.nested e.dense e.u e.v e.mem e.weak
    have hb := ((e.continuous_error.tendsto e.u).comp hv).neg
    rw [e.error_at_u] at hb
    exact hb
  · intro j k
    rw [(ex j).stokes]
    linarith [(ex j).levi k]

/-- Theorem 1.1, starting at the local exhaustion data and the geometric
identities. The strong convergence of the Dirichlet solutions, the passage
to the limit, cancellation of cutoff errors, and the energy comparison
are all carried out here or in the lemmas above. -/
theorem intersection_of_local_exhaustions (T : E →ₗ[ℝ] F) (A H : E) (q : ℝ)
    (D : Submodule ℝ E) (hH : H ∈ D)
    (hq : square T A = (2 * Real.pi) ^ 2 * q)
    (hmixed : ∀ Z ∈ D, mixed T A Z = 0)
    (hlap : (4 * Real.pi) • T H = (2 : ℝ) • T A)
    (W : ι → E →ₗ[ℝ] E) (P : ι → F →ₗ[ℝ] F)
    (hWs : ∀ j x y, ⟪W j x, y⟫_ℝ = ⟪x, W j y⟫_ℝ)
    (hPs : ∀ j x y, ⟪P j x, y⟫_ℝ = ⟪x, P j y⟫_ℝ)
    (hW : ∀ x, ∑ j, W j (W j x) = x)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (δ : ι → G) (R : G →ₗ[ℝ] ℝ) (hδ : ∑ j, δ j = 0)
    (ex : ∀ j, SmoothExhaustion V (W j H) (P j (T H)) (R (δ j))) :
    q ≤ 0 ∧ (q = 0 ↔ ∃ Z ∈ D, A - (2 * Real.pi) • Z = 0) := by
  apply intersection_and_flatness T A H q D hH hq hmixed hlap
  exact hessian_nonneg_of_local_exhaustions (Energy := fun _ => V) T H W P hWs hPs hW hP δ R hδ ex

/-- The bounded sequence of extensions by zero in Lemma 2.3 admits a
weakly convergent subsequence. The Dirichlet convergence identifies its
distributional limit, using tests supported in the exhausting domains. -/
theorem hessian_subsequence [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {J : Type*} (test : J → E) (pairing : J → V →L[ℝ] ℝ)
    {u : V} {v : ℕ → V} (hv : Tendsto v atTop (𝓝 u))
    (A : ℕ → E) (R : ℝ) (hb : ∀ k, ‖A k‖ ≤ R)
    (ht : ∀ j, ∀ᶠ k in atTop, ⟪A k, test j⟫_ℝ = pairing j (v k)) :
    ∃ B : E, (∀ j, ⟪B, test j⟫_ℝ = pairing j u) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ z : E, Tendsto (fun k => ⟪A (φ k), z⟫_ℝ) atTop (𝓝 ⟪B, z⟫_ℝ) := by
  let e := InnerProductSpace.toDual ℝ E
  let a := fun k => StrongDual.toWeakDual (e (A k))
  have ha (k : ℕ) : a k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := by
    change e (A k) ∈ Metric.closedBall 0 R
    rw [Metric.mem_closedBall,dist_zero_right,e.norm_map]
    exact hb k
  obtain ⟨b,_,φ,hφ,hb'⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 R ha
  let B := e.symm (WeakDual.toStrongDual b)
  have hlim (z : E) :
      Tendsto (fun k => ⟪A (φ k), z⟫_ℝ) atTop (𝓝 ⟪B, z⟫_ℝ) := by
    change Tendsto (fun k => e (A (φ k)) z) atTop (𝓝 (e (e.symm (WeakDual.toStrongDual b)) z))
    rw [e.apply_symm_apply]
    exact ((WeakDual.eval_continuous z).tendsto b).comp hb'
  refine ⟨B,?_,φ,hφ,hlim⟩
  intro j
  apply tendsto_nhds_unique (hlim (test j))
  exact (((pairing j).continuous.continuousAt.tendsto.comp hv).comp
    hφ.tendsto_atTop).congr' ((hφ.tendsto_atTop.eventually (ht j)).mono fun _ h => h.symm)

/-- Input on the smooth subdomains of Lemma 2.3. Here u is χf and rhs
is Δu/(4π). The two subspaces are the zero extensions in the Dirichlet
space and in L². Stokes is used on each subdomain both with and without
the partition weight. The tests represent compactly supported smooth
forms and pairing denotes the action of the distributional Hessian. -/
structure DirichletExhaustion (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : E →ₗ[ℝ] F) (W : E →ₗ[ℝ] E) (P : F →ₗ[ℝ] F) (H : E) (B : ℝ) where
  S : ℕ → Submodule ℝ V
  nested : Monotone S
  dense : Dense (⋃ k, (S k : Set V))
  complete : ∀ k, CompleteSpace (S k)
  u : V
  load : V →L[ℝ] ℝ
  equation : ∀ z, ⟪u,z⟫_ℝ = -load z
  rhs : F
  Q : ℕ → Submodule ℝ F
  nestedQ : Monotone Q
  approx_rhs : rhs ∈ closure (⋃ k, (Q k : Set F))
  local_trace : P rhs = P (T H)
  test : Set E
  pairing : E → V →L[ℝ] ℝ
  testsAt : ℕ → Set E
  exhaust : ∀ j ∈ test, ∀ᶠ k in atTop, j ∈ testsAt k
  identify : ∀ Z, (∀ j ∈ test, ⟪Z,j⟫_ℝ = pairing j u) → W Z = W H
  error : V →L[ℝ] V →L[ℝ] ℝ
  error_at_u : error u u = B
  smooth : ∀ k (v : S k), (∀ z : S k, ⟪v,z⟫_ℝ = -load (z : V)) →
    ∃ A : E, T A ∈ Q k ∧ (∀ z ∈ Q k, ⟪rhs,z⟫_ℝ = ⟪T A,z⟫_ℝ) ∧
      0 ≤ square T A ∧
      (∃ b : ℝ, 0 ≤ b ∧ ‖P (T A)‖ ^ 2 - ‖W A‖ ^ 2 = b - error v v) ∧
      ∀ j ∈ test, j ∈ testsAt k → ⟪A,j⟫_ℝ = pairing j v


/-- Apply the Riesz construction to the restricted loads. The L²
projection represents multiplication by the characteristic function of
the exhausting domain in the formula for the trace in Lemma 2.3. -/
theorem DirichletExhaustion.toSmooth [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] F} {W : E →ₗ[ℝ] E} {P : F →ₗ[ℝ] F} {H : E} {B : ℝ}
    (d : DirichletExhaustion V T W P H B)
    (hs : ∀ x y, ⟪W x,y⟫_ℝ = ⟪x,W y⟫_ℝ) (hp : Continuous P) :
    Nonempty (SmoothExhaustion V (W H) (P (T H)) B) := by
  have solve (k : ℕ) : ∃ w : d.S k, ∀ z : d.S k, ⟪w,z⟫_ℝ = -d.load z := by
    let := d.complete k
    exact (weak_dirichlet (d.load.comp (d.S k).subtypeL)).exists
  choose w hw using solve
  let v := fun k => (w k : V)
  have hweak (k : ℕ) (z : V) (hz : z ∈ d.S k) : ⟪d.u,z⟫_ℝ = ⟪v k,z⟫_ℝ :=
    (d.equation z).trans (hw k ⟨z,hz⟩).symm
  have hv := dirichlet_convergence d.S d.nested d.dense d.u v (fun k => (w k).property) hweak
  choose A hA using fun k => d.smooth k (w k) (hw k)
  have ht := dirichlet_convergence_of_mem_closure d.Q d.nestedQ d.rhs d.approx_rhs
    (fun k => T (A k))
    (fun k => (hA k).1) (fun k => (hA k).2.1)
  have hbound (k : ℕ) : ‖A k‖ ≤ ‖d.rhs‖ := by
    have he := (hA k).2.1 _ (hA k).1
    rw [real_inner_self_eq_norm_sq] at he
    have hl := sq_nonneg ‖d.rhs - T (A k)‖
    rw [norm_sub_sq_real,he] at hl
    have hsq : 0 ≤ ‖T (A k)‖ ^ 2 - ‖A k‖ ^ 2 := (hA k).2.2.1
    nlinarith [norm_nonneg d.rhs,norm_nonneg (A k)]
  have htest (j : d.test) :
      ∀ᶠ k in atTop, ⟪A k,(j : E)⟫_ℝ = d.pairing j (v k) := by
    filter_upwards [d.exhaust j j.property] with k hk
    exact (hA k).2.2.2.2 j j.property hk
  obtain ⟨Z,hZ,φ,hφ,hlim⟩ := hessian_subsequence (fun j : d.test => j.val)
    (fun j => d.pairing j) hv A _ hbound htest
  have hloc := d.identify Z (fun j hj => hZ ⟨j,hj⟩)
  choose b hb using fun k => (hA k).2.2.2.1
  refine ⟨{
    S := d.S ∘ φ
    nested := d.nested.comp hφ.monotone
    dense := ?_
    u := d.u
    v := v ∘ φ
    mem := fun k => (w (φ k)).property
    weak := fun k => hweak (φ k)
    error := fun z => d.error z z
    continuous_error := d.error.continuous.clm_apply continuous_id
    error_at_u := d.error_at_u
    A := fun k => W (A (φ k))
    t := fun k => P (T (A (φ k)))
    weak_hessian := ?_
    strong_trace := ?_
    boundary := b ∘ φ
    levi := fun k => (hb (φ k)).1
    stokes := fun k => (hb (φ k)).2 }⟩
  · apply d.dense.mono
    intro z hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨k,d.nested (hφ.id_le k) hk⟩
  · intro z
    rw [← hloc,hs]
    simpa only [hs] using hlim (W z)
  · rw [← d.local_trace]
    exact ((hp.tendsto _).comp ht).comp hφ.tendsto_atTop

/-- Lemma 2.2 using the smooth subdomains of Lemma 2.3. The limits
of the solutions, traces and Hessians are derived in the proof. -/
theorem hessian_nonneg_of_dirichlet_exhaustions
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    (T : E →ₗ[ℝ] F) (H : E)
    (W : ι → E →ₗ[ℝ] E) (P : ι → F →ₗ[ℝ] F)
    (hWs : ∀ j x y, ⟪W j x, y⟫_ℝ = ⟪x, W j y⟫_ℝ)
    (hPs : ∀ j x y, ⟪P j x, y⟫_ℝ = ⟪x, P j y⟫_ℝ)
    (hW : ∀ x, ∑ j, W j (W j x) = x)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (δ : ι → G) (R : G →ₗ[ℝ] ℝ) (hδ : ∑ j, δ j = 0)
    (ex : ∀ j, DirichletExhaustion (Energy j) T (W j) (P j) H (R (δ j))) :
    0 ≤ square T H := by
  have hP' (j : ι) : Continuous (P j) := by
    refine ((P j).mkContinuous 1 ?_).continuous
    intro z
    have he := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ‖P i z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [partition_norm_sq P hPs hP z] at he
    rw [one_mul]
    nlinarith [norm_nonneg z,norm_nonneg (P j z)]
  exact hessian_nonneg_of_local_exhaustions (Energy := Energy) T H W P hWs hPs hW hP δ R hδ
    (fun j => ((ex j).toSmooth (hWs j) (hP' j)).some)

/-- Theorem 1.1 in the curvature model using the Dirichlet data
and the two identities (2.9). -/
theorem intersection_of_dirichlet_exhaustions
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    (T : E →ₗ[ℝ] F) (A H : E) (q : ℝ)
    (D : Submodule ℝ E) (hH : H ∈ D)
    (hq : square T A = (2 * Real.pi) ^ 2 * q)
    (hmixed : ∀ Z ∈ D, mixed T A Z = 0)
    (hlap : (4 * Real.pi) • T H = (2 : ℝ) • T A)
    (W : ι → E →ₗ[ℝ] E) (P : ι → F →ₗ[ℝ] F)
    (hWs : ∀ j x y, ⟪W j x, y⟫_ℝ = ⟪x, W j y⟫_ℝ)
    (hPs : ∀ j x y, ⟪P j x, y⟫_ℝ = ⟪x, P j y⟫_ℝ)
    (hW : ∀ x, ∑ j, W j (W j x) = x)
    (hP : ∀ x, ∑ j, P j (P j x) = x)
    (δ : ι → G) (R : G →ₗ[ℝ] ℝ) (hδ : ∑ j, δ j = 0)
    (ex : ∀ j, DirichletExhaustion V T (W j) (P j) H (R (δ j))) :
    q ≤ 0 ∧ (q = 0 ↔ ∃ Z ∈ D, A - (2 * Real.pi) • Z = 0) := by
  apply intersection_and_flatness T A H q D hH hq hmixed hlap
  exact hessian_nonneg_of_dirichlet_exhaustions (Energy := fun _ => V) T H W P hWs hPs hW hP δ R hδ ex

end Assembly

end DivisorNeighborhoods.Trace
