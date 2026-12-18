module

public import Bridges.LectureMetric
public import ANNS.ChapterIII.Realize11
public import ANNS.ChapterIII.RiemannianVolume

/-!
# From ANNS III.1 exterior words to the alternating forms used in §4

The algebra homomorphism is specified on both types of coordinate
differentials. Its restriction to real (1,1)-forms is the realization
of ANNS (95). Its normalization in top degree follows from the
Riemannian Gram determinant in ANNS III.1.25.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Complex
open scoped Matrix ComplexOrder ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- The first n letters are dz, the second n are their conjugates. -/
def letterForm (n : ℕ) : Letters n →ₗ[ℂ] Piece (H n) 1 where
  toFun v :=
    (∑ i : Fin n, v (Fin.castAdd n i) • NormalCoordinates.coord i) +
    (∑ i : Fin n, v (Fin.natAdd n i) • FormConjugation.bar (NormalCoordinates.coord i))
  map_add' u v := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_add,Finset.smul_sum]

def realize (n : ℕ) : Alg n →ₐ[ℂ] Total (H n) :=
  ExteriorAlgebra.lift ℂ ⟨put.comp (letterForm n),fun _ => one_sq _⟩

theorem realize_hol (i : Fin n) :
    realize n (gen .hol (e i)) = put (NormalCoordinates.coord i) := by
  rw [realize,gen,ExteriorAlgebra.lift_ι_apply,LinearMap.comp_apply]
  simp only [letterForm,letter,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right]
  simp [e,Pi.single_apply,ite_smul]

theorem realize_anti (i : Fin n) :
    realize n (gen .anti (e i)) =
      put (FormConjugation.bar (NormalCoordinates.coord i)) := by
  rw [realize,gen,ExteriorAlgebra.lift_ι_apply,LinearMap.comp_apply]
  simp only [letterForm,letter,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.append_right]
  simp [e,Pi.single_apply,ite_smul]

theorem realize_matrix (a : H n → Mat n) (z : H n) :
    realize n (ppForm singleRow (a z)) = put (NormalCoordinates.form a z) := by
  simp only [ppForm,singleRow_words,pair_single,e_conj,map_sum,map_smul,map_mul,
    realize_hol,realize_anti,put_mul,NormalCoordinates.form,NormalCoordinates.basic]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,mul_comm (a z i j)]

theorem realize_agrees (A : Mat n) :
    realize n (ppForm singleRow A) = put (realize11 (ppForm singleRow A)) := by
  let a := fun _ : H n => A
  rw [realize_matrix a 0,realize11_ppForm a 0]

theorem realize_volume {a : H n → Mat n} {z : H n} (ha : (a z).PosDef) :
    realize n (riemannianVolume (a z)) =
      divided (put (NormalCoordinates.form a z)) n := by
  rw [remark_1_25_volume ha,map_smul,map_pow,realize_matrix,divided]

end DivisorNeighborhoods.Lecture
