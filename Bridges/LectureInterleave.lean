module

public import Bridges.LectureExterior
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Ordered real and imaginary coordinates

The real coordinates occur in pairs, so that the normalized orientation
of ANNS is positive. The change to complex notation preserves Lebesgue
measure. We prove this on measurable rectangles, allowing infinite sides.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent OneOne
open Complex MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {n : ℕ}

def indexPair (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

theorem pair_succ (i : Fin n) (j : Fin 2) :
    indexPair (n+1) (i.succ,j) = (indexPair n (i,j)).succ.succ := by
  apply Fin.ext
  change j.val + 2 * (i.val+1) = j.val + 2 * i.val + 1 + 1
  omega

def split (n : ℕ) : H n ≃L[ℝ] (Fin (2*n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z k => basisOneI.equivFun (z ((indexPair n).symm k).1)
        ((indexPair n).symm k).2
      invFun := fun y i => basisOneI.equivFun.symm (fun j => y (indexPair n (i,j)))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
      left_inv := by
        intro z
        funext i
        simp
      right_inv := by
        intro y
        funext k
        obtain ⟨⟨i,j⟩,rfl⟩ := (indexPair n).surjective k
        fin_cases j <;> simp }

theorem split_pair (z : H n) (i : Fin n) (j : Fin 2) :
    split n z (indexPair n (i,j)) = measurableEquivPi (z i) j := by
  change basisOneI.equivFun (z ((indexPair n).symm (indexPair n (i,j))).1)
    ((indexPair n).symm (indexPair n (i,j))).2 = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem split_volume (n : ℕ) :
    MeasurePreserving (split n) volume volume := by
  have hm := (split n).continuous.measurable
  refine ⟨hm,?_⟩
  symm
  refine Measure.pi_eq ?_
  intro s hs
  let t := fun i : Fin n => univ.pi (fun j : Fin 2 => s (indexPair n (i,j)))
  have he : (split n) ⁻¹' univ.pi s =
      univ.pi (fun i => measurableEquivPi ⁻¹' t i) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,t]
    rw [← (indexPair n).forall_congr_right]
    simp only [Prod.forall,split_pair]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,volume_pi_pi,
    ← (indexPair n).prod_comp (fun k => volume (s k)), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [volume_preserving_equiv_pi.measure_preimage_emb measurableEquivPi.measurableEmbedding,
    volume_pi_pi]

theorem combine_volume (n : ℕ) :
    MeasurePreserving (split n).symm volume volume :=
  (split_volume n).symm (split n).toHomeomorph.toMeasurableEquiv

theorem combine_real (i : Fin n) :
    (split n).symm (Pi.single (indexPair n (i,0)) 1) = e i := by
  apply (split n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext k
  obtain ⟨⟨l,j⟩,rfl⟩ := (indexPair n).surjective k
  rw [split_pair]
  fin_cases j <;> by_cases h : l = i <;> simp [e,h]

theorem combine_imag (i : Fin n) :
    (split n).symm (Pi.single (indexPair n (i,1)) 1) = I • e i := by
  apply (split n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext k
  obtain ⟨⟨l,j⟩,rfl⟩ := (indexPair n).surjective k
  rw [split_pair]
  fin_cases j <;> by_cases h : l = i <;> simp [e,h]

end DivisorNeighborhoods.Lecture
