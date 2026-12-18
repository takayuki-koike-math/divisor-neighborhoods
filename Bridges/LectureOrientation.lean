module

public import Bridges.LectureInterleave
public import Bridges.LectureDegree

/-!
# Evaluation on the ordered real basis

The ANNS real volume evaluates to one on (e₀, i e₀, e₁, i e₁, …).
Consequently a top form with complex density c has coordinate
coefficient 2ⁿ c with respect to ordinary Lebesgue measure on ℂⁿ.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler Complex ANNS.ScalarExteriorProduct
open scoped ComplexConjugate Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {n m : ℕ}

theorem realize_area (i : Fin n) :
    let b := LinearEquiv.refl ℂ (H n)
    realize n (dx i * dy i) = put (row b i) * put (col b i) := by
  intro b
  have hr : row b i = (I/2) • NormalCoordinates.coord i := rfl
  have hc : col b i = FormConjugation.bar (NormalCoordinates.coord i) := rfl
  have he := area i
  rw [omegaRow,oneRow] at he
  have hx : dx i * dy i = (2:ℂ)⁻¹ • (I • (gen .hol (e i) * gen .anti (e i))) := by
    rw [he,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [hx,map_smul,map_smul,map_mul,realize_hol,realize_anti,hr,hc,put_mul,put_mul,
    smul_smul,div_eq_mul_inv,mul_comm (2:ℂ)⁻¹,← map_smul]
  apply congrArg put
  exact congrArg (fun g : Piece (H n) 1 →L[ℂ] Piece (H n) 2 =>
    g (FormConjugation.bar (NormalCoordinates.coord i)))
      (((wedgeCLM (E := H n) (p := 1) (q := 1)).map_smul
        (I * 2⁻¹) (NormalCoordinates.coord i)).symm)

private theorem ordered_product (f : Fin m → Fin n) (hf : Function.Injective f)
    (s : Fin (2*m) → H n) (hr : ∀ i, s (indexPair m (i,0)) = e (f i))
    (hi : ∀ i, s (indexPair m (i,1)) = I • e (f i)) :
    ∃ a : Piece (H n) (2*m),
      realize n (List.ofFn (fun i => dx (f i) * dy (f i))).prod = put a ∧ a s = 1 := by
  let : Ring (Total (H n)) := inferInstance
  induction m with
  | zero => exact ⟨scalar 1,by simp [put_scalar],rfl⟩
  | succ m ih =>
    let t := fun j : Fin (2*m) => s j.succ.succ
    let b := LinearEquiv.refl ℂ (H n)
    let i := f 0
    have ht (j : Fin m) : t (indexPair m (j,0)) = e (f j.succ) := by
      rw [← hr,pair_succ]
    have hu (j : Fin m) : t (indexPair m (j,1)) = I • e (f j.succ) := by
      rw [← hi,pair_succ]
    obtain ⟨a,ha,hv⟩ := ih (fun j => f j.succ) (hf.comp (Fin.succ_injective m)) t ht hu
    have hz (k : Fin (2*m)) : b (t k) i = 0 := by
      obtain ⟨⟨j,l⟩,rfl⟩ := (indexPair m).surjective k
      have hn : f 0 ≠ f j.succ := hf.ne (Fin.succ_ne_zero j).symm
      fin_cases l <;> simp [b,ht,hu,i,e,hn]
    have hs : s = Fin.cons (axis b i) (Fin.cons (I • axis b i) t) := by
      have h₁ : s 0 = axis b i := hr 0
      have h₂ : s (Fin.succ 0) = I • axis b i := hi 0
      rw [← h₂,← h₁]
      funext j
      refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun k => ?_) l) j
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ,Fin.cons_zero]
      · simp only [Fin.cons_succ]; rfl
    refine ⟨wedge (p := 2*m+1) (q := 1) (wedge a (row b i)) (col b i),?_,?_⟩
    · rw [List.ofFn_succ,List.prod_cons,map_mul,ha,realize_area,put_mul,
        (two_commute _ a).eq]
      erw [← put_mul (wedge a (row b i)) (col b i),← put_mul a (row b i),
        ← put_mul (row b i) (col b i)]
      exact (mul_assoc (put a) (put (row b i)) (put (col b i))).symm
    · rw [hs]
      exact (axis_volume b i a t hz).trans hv

theorem eval_oriented (n : ℕ) :
    part (2*n) (realize n (orientedVolume n))
      (fun j => (split n).symm (Pi.single j 1)) = 1 := by
  obtain ⟨a,ha,h⟩ := ordered_product id Function.injective_id
    (fun j => (split n).symm (Pi.single j 1)) combine_real combine_imag
  simp only [id_eq] at ha
  rw [orientedVolume,ha,part_put,h]

open ANNS.BoxFormStokes
variable {k : ℕ}

/-- Use the real dimension required for the ANNS Stokes chart, with
its last coordinate distinguished in the boundary argument. -/
def LebesgueFrame (T : BoxFormStokes.Model k ≃L[ℝ] H n) : Prop :=
  MeasureTheory.MeasurePreserving T MeasureTheory.volume MeasureTheory.volume ∧
    part (k+1) (realize n (orientedVolume n)) (T ∘ BoxFormStokes.frame k) = 1

theorem lebesgue_frame (hd : 2*n = k+1) :
    ∃ T : BoxFormStokes.Model k ≃L[ℝ] H n, LebesgueFrame T := by
  have aux (d : ℕ) (hed : 2*n = d) : ∃ T : (Fin d → ℝ) ≃L[ℝ] H n,
      MeasureTheory.MeasurePreserving T MeasureTheory.volume MeasureTheory.volume ∧
      part d (realize n (orientedVolume n)) (fun j => T (Pi.single j 1)) = 1 := by
    subst d
    exact ⟨(split n).symm,combine_volume n,eval_oriented n⟩
  exact aux (k+1) hd

variable {T : BoxFormStokes.Model k ≃L[ℝ] H n}

theorem LebesgueFrame.evaluate (ht : LebesgueFrame T) {v : Alg n} (hv : ofType n n v) :
    part (k+1) (realize n v) (T ∘ BoxFormStokes.frame k) = 2^n * density n v := by
  have he := top_density (ofType_iff.mp hv)
  conv_lhs => rw [he]
  rw [volume_real,map_smul,map_smul,map_smul,map_smul,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    ht.2,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

theorem LebesgueFrame.metric (ht : LebesgueFrame T)
    (a : H n → Mat n) {z : H n} (ha : (a z).PosDef) :
    part (k+1) (divided (put (NormalCoordinates.form a z)) n) (T ∘ BoxFormStokes.frame k) =
      2^n * (a z).det := by
  rw [← realize_volume ha,riemannianVolume_eq ha,volume_real,map_smul,map_smul,
    map_smul,map_smul,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    ht.2,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

end DivisorNeighborhoods.Lecture
