module

public import Bridges.LectureExterior
public import ANNS.ChapterIII.TopCoefficient

/-!
# Recovering ANNS top forms from their alternating representatives

It suffices to prove injectivity in bidegree (n,n). We first relate
the tensor-product definition of type to the span of the paired words
of III.1.5, then use their determinant formula and the nonvanishing of
the realized volume.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Complex
open scoped Matrix ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n k l : ℕ} {v w : Alg n}

def paired (n k : ℕ) : Submodule ℂ (Alg n) :=
  Submodule.span ℂ {x | ∃ r s : Fin k → H n, x = pair r s}

theorem pair_mem (r s : Fin k → H n) : pair r s ∈ paired n k :=
  Submodule.subset_span ⟨r,s,rfl⟩

theorem ofType_iff : ofType k k v ↔ v ∈ paired n k := by
  constructor
  · intro hv
    have he : forms ℂ n k k ≤ Submodule.comap (TensorProduct.lid ℂ (Alg n)).toLinearMap
        (paired n k) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c,r,s,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,LinearEquiv.coe_coe,TensorProduct.lid_tmul]
      apply Submodule.smul_mem
      have h := (paired n k).smul_mem (I ^ (k*k))⁻¹
        (pair_mem r (fun i => conj (s i)))
      simp only [pair,starRingEnd_self_apply,inv_smul_smul₀ (pow_ne_zero _ I_ne_zero)] at h
      exact h
    have ht := he hv
    rw [Submodule.mem_comap,LinearEquiv.coe_coe,TensorProduct.lid_tmul,one_smul] at ht
    exact ht
  · intro hv
    unfold ofType
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨r,s,rfl⟩ := h
      rw [pair,TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (pure_mem _ _ _)
    | zero => simp
    | add _ _ _ _ hx hy =>
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx =>
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ hx

theorem paired_mul (hv : v ∈ paired n k) (hw : w ∈ paired n l) :
    v * w ∈ paired n (k+l) := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (LinearMap.mul ℂ (Alg n))
    ?_ v w hv hw
  rintro _ ⟨r,s,rfl⟩ _ ⟨u,t,rfl⟩
  change pair r s * pair u t ∈ _
  rw [pair_append]
  exact pair_mem _ _

theorem matrix_mem (A : Mat n) : ppForm singleRow A ∈ paired n 1 := by
  unfold ppForm
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (pair_mem _ _)

theorem matrix_power_mem (A : Mat n) (k : ℕ) :
    ppForm singleRow A ^ k ∈ paired n k := by
  induction k with
  | zero =>
    simpa [pair,word_zero] using pair_mem (0 : Fin 0 → H n) 0
  | succ _ ih =>
    rw [pow_succ]
    exact paired_mul ih (matrix_mem _)

theorem top_density (hv : v ∈ paired n n) : v = density n v • volume n := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r,s,rfl⟩ := h
    have he := pair_det (Matrix.of r) (Matrix.of s)
    change pair r s = _ at he
    rw [he,map_smul,density_volume,smul_eq_mul,mul_one]
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [map_add,add_smul,← hx,← hy]
  | smul _ _ _ hx =>
    rw [map_smul,smul_eq_mul,← smul_smul,← hx]

theorem realize_volume_ne (n : ℕ) : realize n (volume n) ≠ 0 := by
  let a := fun _ : H n => (1 : Mat n)
  have hp : (a 0).PosDef := Matrix.PosDef.one
  let b := (fundamental_positive hp).unitary (LinearEquiv.refl ℂ (H n))
  have hω : Kahler.omega b = NormalCoordinates.form a 0 :=
    (fundamental_positive hp).unitary_spec _
  have he := realize_volume hp
  rw [riemannianVolume_eq hp,show (a 0).det = 1 from Matrix.det_one,one_smul,← hω] at he
  rw [he]
  simpa only [Kahler.vol,Fintype.card_fin] using Kahler.volume_ne b

theorem realize_top_injective (hv : ofType n n v) (hw : ofType n n w)
    (he : realize n v = realize n w) : v = w := by
  rw [top_density (ofType_iff.mp hv),top_density (ofType_iff.mp hw)] at he ⊢
  rw [map_smul,map_smul] at he
  have h : density n v = density n w := by
    have hz : (density n v - density n w) • realize n (volume n) = 0 := by
      exact (sub_smul (density n v) (density n w) (realize n (volume n))).trans
        (sub_eq_zero.mpr he)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (realize_volume_ne n))
  rw [h]

end DivisorNeighborhoods.Lecture
