module

public import Bridges.Levi
public import ANNS.ChapterIII.LeviDdc

/-!
# The normalization of the ANNS III.1 complex Hessian

The ANNS pairing is linear in its first variable. In our matrix representation
the first variable indexes the column. In particular a transpose and the
positive factor π occur in the comparison with the Wirtinger Hessian.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Hypersurface
open Kahler Coefficients Filter Complex
open scoped Topology ContDiff Manifold Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 860000

variable {n : ℕ} {f : H n → ℝ} {z : H n}

/-- The two definitions of the real differential form agree without a factor. -/
theorem ddc_agrees (hf : ContDiffAt ℝ 2 f z) (u v : H n) :
    Connection.ddc f z ![u,v] = Complex.ofReal (Cartesian.ddc f z u v) := by
  rw [Kahler.ddc_eval hf]
  apply congrArg Complex.ofReal
  rw [div_eq_iff (by positivity : (4 : ℝ) * Real.pi ≠ 0),mul_comm (Cartesian.ddc _ _ _ _),
    Cartesian.ddc_eval hf]
  rfl

theorem levi_pair (hf : ContDiffAt ℝ 2 f z) (u v : H n) :
    Hypersurface.form f z u v =
      (Real.pi : ℂ) * Real11.polar (Connection.ddc f z) u v := by
  rw [form_pair hf,Real11.polar,ddc_agrees hf,ddc_agrees hf]

theorem levi_diagonal (hf : ContDiffAt ℝ 2 f z) (u : H n) :
    (Hypersurface.form f z u u).re =
      Real.pi * thetaEntry (Connection.ddc f z) u := by
  rw [(form_parts hf u u).1,thetaEntry,ddc_agrees hf,Complex.ofReal_re]

/-- In particular smooth plurisubharmonicity can be checked on the
usual complex matrix of mixed Wirtinger derivatives. -/
theorem semipositive_iff (hf : ContDiffAt ℝ 2 f z) :
    (Levi.hessian (Hypersurface.lift f) z).PosSemidef ↔
      ∀ u, 0 ≤ thetaEntry (Connection.ddc f z) u := by
  have he (u : H n) : OneOne.h (Levi.hessian (Hypersurface.lift f) z) u u =
      Hypersurface.form f z u u := (Levi.levi_matrix (smooth_lift hf) u u).symm
  constructor
  · intro hp u
    have hv := (Complex.nonneg_iff.mp (OneOne.h_semidef hp u)).1
    rw [he,levi_diagonal hf] at hv
    exact nonneg_of_mul_nonneg_right hv Real.pi_pos
  · intro hp
    apply Matrix.posSemidef_transpose_iff.mp
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Levi.hessian_real (smooth_lift hf) (.of_forall (lift_real f))).transpose
    intro u
    change 0 ≤ OneOne.h (Levi.hessian (Hypersurface.lift f) z) u u
    rw [he,Complex.nonneg_iff,levi_diagonal hf]
    exact ⟨mul_nonneg Real.pi_pos.le (hp u), by rw [form_real_diag hf, Complex.ofReal_im]⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {Φ : X → ℝ} {U : Set X} {x : X}

/-- ANNS III.1.11, in the manifold chart centered at x. -/
def complexHessian (n : ℕ) [ChartedSpace (H n) X] (Φ : X → ℝ) (x : X) : OneOne.Mat n :=
  Levi.hessian (Hypersurface.lift (localFn (H n) Φ x)) (chartAt (H n) x x)

theorem matrix_comparison (hf : SmoothAt (H n) Φ x) :
    complexHessian n Φ x =
      (Real.pi : ℂ) • (leviMatrix (LinearEquiv.refl ℂ (H n)) Φ x)ᵀ := by
  ext i j
  change Hypersurface.form (localFn (H n) Φ x) (chartAt (H n) x x) (OneOne.e i) (OneOne.e j) =
    (Real.pi : ℂ) * _
  rw [levi_pair hf.two,Matrix.transpose_apply]
  simp only [leviMatrix,Module.Basis.coe_ofEquivFun]
  rfl

theorem hessian_rank (hf : SmoothAt (H n) Φ x) :
    (complexHessian n Φ x).rank = complexRank (H n) Φ x := by
  rw [matrix_comparison hf,Hypersurface.rank_scale _ Real.pi_ne_zero,Matrix.rank_transpose]
  exact hf.rank_in_basis _

theorem psh_iff (ho : IsOpen U) :
    SmoothPsh (H n) Φ U ↔ ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ Φ U ∧
      ∀ x ∈ U, (complexHessian n Φ x).PosSemidef := by
  constructor
  · intro hp
    exact ⟨hp.smooth,fun x hx =>
      (semipositive_iff (hp.at_point ho hx).two).mpr (hp.semipos x hx)⟩
  · rintro ⟨hs,hp⟩
    refine ⟨hs,fun x hx => ?_⟩
    have h : SmoothAt (H n) Φ x :=
      Coordinates.smooth_pull (hs.contMDiffAt (ho.mem_nhds hx))
    exact (semipositive_iff h.two).mp (hp x hx)

end DivisorNeighborhoods.Lecture
