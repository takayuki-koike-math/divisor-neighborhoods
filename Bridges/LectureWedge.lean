module

public import Bridges.LectureHessian

/-!
# Top exterior identities in the ANNS algebra

A is the metric matrix at the given point. No unitary coordinates,
spectral data, density comparison, orientation or wedge rule are inputs.
The eigenvalues are for ddᶜf relative to the fundamental form of A.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Complex Kahler
open scoped Matrix ComplexOrder ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {n : ℕ} {z : H n} {f g : H n → ℝ} {A : Mat n} {v : Alg n} {c : ℂ}

/-- A unitary frame for the real metric 2 Re A of ANNS III.1.25. -/
def frame (ha : A.PosDef) : H n ≃ₗ[ℂ] H n :=
  (fundamental_positive (a := fun _ : H n => A) (z := 0) ha).unitary
    (LinearEquiv.refl ℂ (H n))

theorem realize_metric (ha : A.PosDef) :
    realize n (ppForm singleRow A) = put (Kahler.omega (frame ha)) := by
  rw [realize_matrix (fun _ : H n => A) 0,frame,Positive.unitary_spec]

theorem realize_divided (ha : A.PosDef) :
    realize n (riemannianVolume A) = vol (frame ha) := by
  rw [remark_1_25_volume ha,map_smul,map_pow,realize_metric ha,vol,Fintype.card_fin,divided]

theorem coefficient (ha : A.PosDef) (hv : v ∈ paired n n)
    (hc : realize n v = c • vol (frame ha)) : v = c • riemannianVolume A := by
  apply realize_top_injective (ofType_iff.mpr hv)
  · rw [ofType_iff,remark_1_25_volume ha]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (matrix_power_mem A n))
  · rw [map_smul,realize_divided ha,hc]

theorem density_eq (ha : A.PosDef) (hc : v = c • riemannianVolume A) :
    density n v = c * A.det := by
  rw [hc,riemannianVolume_eq ha,map_smul,map_smul,density_volume,
    smul_eq_mul,smul_eq_mul,mul_one]

def eigen (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :=
  (ddc_real hf).values (frame ha)

def eigenAxes (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :=
  axis (spectral (frame ha) ((ddc_real hf).herm (frame ha)))

theorem trace_identity (hn : 1 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :
    complexLevi f z * ppForm singleRow A ^ (n-1) =
      (((n-1).factorial : ℂ) * ∑ i, (eigen ha hf i : ℂ)) • riemannianVolume A := by
  have hv := paired_mul (complexLevi_mem f z) (matrix_power_mem A (n-1))
  rw [show 1+(n-1) = n by omega] at hv
  apply coefficient ha hv
  rw [map_mul,map_pow,realize_ddc hf,realize_metric ha]
  have e := trace_eigen (frame ha) (by simpa using hn) (ddc_real hf)
  rw [Coefficients.zFactor,Fintype.card_fin,ofReal_mul,ofReal_natCast,ofReal_sum] at e
  exact e

theorem mixed_mem (hn : 2 ≤ n) (f g : H n → ℝ) (z : H n) (A : Mat n) :
    complexLevi g z * (complexLevi f z * ppForm singleRow A ^ (n-2)) ∈ paired n n := by
  have hv := paired_mul (complexLevi_mem g z)
    (paired_mul (complexLevi_mem f z) (matrix_power_mem A (n-2)))
  rw [show 1+(1+(n-2)) = n by omega] at hv
  exact hv

/-- The diagonal of the second form uses the eigenvectors of the first. -/
theorem mixed_identity (hn : 2 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    complexLevi g z * (complexLevi f z * ppForm singleRow A ^ (n-2)) =
      (((n-2).factorial : ℂ) * (Coefficients.pair (eigen ha hf)
        (Coefficients.thetaEntry (Connection.ddc g z) ∘ eigenAxes ha hf) : ℂ)) •
      riemannianVolume A := by
  apply coefficient ha (mixed_mem hn f g z A)
  rw [map_mul,map_mul,map_pow,realize_ddc hf,realize_ddc hg,realize_metric ha]
  have e := mixed_top (frame ha) (by simpa using hn) (ddc_real hf) (ddc_real hg)
  rw [Coefficients.wFactor,Fintype.card_fin,ofReal_mul,ofReal_natCast] at e
  exact e

theorem square_identity (hn : 2 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :
    complexLevi f z ^ 2 * ppForm singleRow A ^ (n-2) =
      (((n-2).factorial : ℂ) * (Trace.wedgeCoefficient (eigen ha hf) : ℂ)) •
      riemannianVolume A := by
  rw [sq,mul_assoc]
  apply coefficient ha (mixed_mem hn f f z A)
  rw [map_mul,map_mul,map_pow,realize_ddc hf,realize_metric ha]
  have e := square_top (frame ha) (by simpa using hn) (ddc_real hf)
  rw [Coefficients.wFactor,Fintype.card_fin,ofReal_mul,ofReal_natCast] at e
  exact e

theorem square_density (hn : 2 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :
    density n (complexLevi f z ^ 2 * ppForm singleRow A ^ (n-2)) =
      ((n-2).factorial : ℂ) * (Trace.wedgeCoefficient (eigen ha hf) : ℂ) * A.det :=
  density_eq ha (square_identity hn ha hf)

theorem eigen_rank (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z) :
    Growth.leviRank (eigen ha hf) = (Levi.hessian (Hypersurface.lift f) z).rank := by
  rw [eigen,Real11.rank,Real11.matrix_rank,levi_rank hf]

/-- A criterion in the lecture's exterior algebra, measured by the ordinary
matrix rank of the complex Hessian. -/
theorem square_zero_iff (hn : 2 ≤ n) (ha : A.PosDef) (hf : ContDiffAt ℝ 2 f z)
    (hp : (Levi.hessian (Hypersurface.lift f) z).PosSemidef) :
    complexLevi f z ^ 2 * ppForm singleRow A ^ (n-2) = 0 ↔
      (Levi.hessian (Hypersurface.lift f) z).rank ≤ 1 := by
  have hne : riemannianVolume A ≠ 0 := by
    intro e
    exact volume_ne (frame ha) ((realize_divided ha).symm.trans
      ((congrArg (realize n) e).trans (map_zero _)))
  rw [square_identity hn ha hf,smul_eq_zero,or_iff_left hne,
    mul_eq_zero,or_iff_right (by exact_mod_cast Nat.factorial_ne_zero _),
    Complex.ofReal_eq_zero,← eigen_rank ha hf]
  constructor
  · intro hz
    by_contra! hr
    exact (Growth.wedge_pos
      ((ddc_real hf).values_nonneg (frame ha) ((semipositive_iff hf).mp hp)) hr).ne' hz
  · intro hr
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split
    · rfl
    · rename_i hij
      by_contra he
      obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp he
      exact hr.not_gt (Finset.one_lt_card.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
         j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hij⟩)

end DivisorNeighborhoods.Lecture
