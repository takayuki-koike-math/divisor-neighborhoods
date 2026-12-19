module

public import Bridges.TraceChartFormsV7
public import ANNS.ChapterIII.ChainCoordinates
public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth

/-!
# The first derivatives of the test forms in (2.8)

Compare the ANNS operators on smooth tensor fields with the exterior
derivative of their real alternating realizations. In the second identity
the action of J on the arguments fixes the factor 4π.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL.ChartTest
open ANNS.ChapterIII ComplexTangent Exterior Lecture Bidegree OneOne Filter
open scoped ContDiff Topology TensorProduct ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {n : ℕ} {U : TopologicalSpace.Opens (H n)} {x : H n}

def readForm (w : Bidegree.Field (Scalar U) n) (z : H n) :=
  realize n (evaluate U z w)

theorem scalar_times (f : Scalar U) (hx : x ∈ U) (v : Total (H n)) :
    GermD x (fun z => f.val z • v) (put (Connection.asForm (fderiv ℝ f.val x)) * v) := by
  have hc : GermD x (fun _ => v) 0 := by
    induction v using total_induction with
    | h₀ => exact GermD.zero
    | h₁ a => exact GermD.constant a
    | h₂ a b ha hb => simpa only [add_zero,Pi.add_def] using ha.sum hb
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (H n) ℂ (Fin 0)).toContinuousLinearEquiv
  have hs : ContDiffAt ℝ ∞ (fun z => scalar (E := H n) (f.val z)) x :=
    L.contDiff.contDiffAt.comp x (scalar_smooth f hx)
  have he : extDeriv (fun z => scalar (E := H n) (f.val z)) x =
      Connection.asForm (fderiv ℝ f.val x) := extDeriv_constOfIsEmpty (𝕜 := ℝ) f.val x
  have h := (GermD.single hs).mul hc
  rw [mul_zero,add_zero,he] at h
  refine h.localize (Eventually.of_forall fun z => ?_)
  rw [Pi.mul_apply,Function.comp_apply,put_scalar]
  exact (Algebra.smul_def _ _).symm

def dz (f : Scalar U) (x : H n) : Piece (H n) 1 :=
  ∑ i, Wirtinger.D f.val x (e i) • NormalCoordinates.coord i

def dbar (f : Scalar U) (x : H n) : Piece (H n) 1 :=
  ∑ i, Wirtinger.Db f.val x (e i) • FormConjugation.bar (NormalCoordinates.coord i)

theorem real_split (f : Scalar U) (hx : x ∈ U) :
    dz f x + dbar f x = Connection.asForm (fderiv ℝ f.val x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let L : Piece (H n) 1 →ₗ[ℂ] ℂ := {
    toFun a := a v
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  change L (dz f x + dbar f x) = fderiv ℝ f.val x (v 0)
  rw [Jacobian.expansion ((scalar_smooth f hx).differentiableAt (by simp)),
    Finset.sum_add_distrib,map_add,dz,dbar,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem read_hol (f : Scalar U) (a : Alg n) (hx : x ∈ U) :
    readForm (derivative (direction U) .hol (f ⊗ₜ[ℂ] a)) x = put (dz f x) * realize n a := by
  let : Ring (Total (H n)) := inferInstance
  have he (i : Fin n) : realize n (basisGen .hol i) = put (NormalCoordinates.coord i) :=
    realize_hol i
  simp only [readForm,derivative,derive_simple,map_sum,evaluate_basic,partial_hol _ _ hx,
    map_smul,map_mul,he,dz,Finset.sum_mul,smul_mul_assoc]

theorem read_anti (f : Scalar U) (a : Alg n) (hx : x ∈ U) :
    readForm (derivative (direction U) .anti (f ⊗ₜ[ℂ] a)) x = put (dbar f x) * realize n a := by
  let : Ring (Total (H n)) := inferInstance
  have he (i : Fin n) : realize n (basisGen .anti i) =
      put (FormConjugation.bar (NormalCoordinates.coord i)) := realize_anti i
  simp only [readForm,derivative,derive_simple,map_sum,evaluate_basic,partial_anti _ _ hx,
    map_smul,map_mul,he,dbar,Finset.sum_mul,smul_mul_assoc]

open Complex

theorem turn_dz (f : Scalar U) (x : H n) :
    pull (Connection.J (H n)) (put (dz f x)) = I • put (dz f x) := by
  have hc (i : Fin n) : pull (Connection.J (H n)) (put (NormalCoordinates.coord i)) =
      I • put (NormalCoordinates.coord i) := by
    rw [pull_put,← map_smul]
    apply congrArg put
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  simp only [dz,map_sum,map_smul,hc,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem turn_dbar (f : Scalar U) (x : H n) :
    pull (Connection.J (H n)) (put (dbar f x)) = (-I) • put (dbar f x) := by
  have hc (i : Fin n) :
      pull (Connection.J (H n)) (put (FormConjugation.bar (NormalCoordinates.coord i))) =
      (-I) • put (FormConjugation.bar (NormalCoordinates.coord i)) := by
    rw [pull_put,← map_smul]
    apply congrArg put
    apply ContinuousAlternatingMap.ext
    intro v
    change conj (I * v 0 i) = -I * conj (v 0 i)
    rw [map_mul,conj_I]
  simp only [dbar,map_sum,map_smul,hc,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem read_d (w : Bidegree.Field (Scalar U) n) (hx : x ∈ U) :
    GermD x (readForm w) (readForm (d (direction U) w) x) := by
  let : Ring (Total (H n)) := inferInstance
  induction w using TensorProduct.inductionOn with
  | tmul f a =>
    rw [d,LinearMap.add_apply,show ∀ u v : Bidegree.Field (Scalar U) n,
        readForm (u+v) x = readForm u x + readForm v x from
      fun u v => by simp only [readForm,map_add],read_hol f a hx,read_anti f a hx,
      ← add_mul,← map_add,real_split f hx]
    refine (scalar_times f hx _).localize (Eventually.of_forall fun z => ?_)
    simp only [readForm,evaluate_basic,map_smul]
  | add u v hu hv =>
    have ha (a b : Bidegree.Field (Scalar U) n) : readForm (a+b) = readForm a + readForm b := by
      funext y; simp only [readForm,map_add,Pi.add_apply]
    rw [map_add,ha,ha,Pi.add_apply]
    exact hu.sum hv

theorem read_dc (w : Bidegree.Field (Scalar U) n) (hx : x ∈ U) :
    GermD x (Kahler.turn (H n) (H n) (readForm w))
      (Kahler.scale • pull (Connection.J (H n)) (readForm (dc (direction U) w) x)) := by
  let : Ring (Total (H n)) := inferInstance
  induction w using TensorProduct.inductionOn with
  | tmul f a =>
    have hs : Kahler.scale * dcScale * I = 1 := by
      have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [Kahler.scale,dcScale,ofReal_mul,ofReal_ofNat]
      field_simp
    have he (u v : Bidegree.Field (Scalar U) n) :
        readForm (dcScale • (u-v)) x = dcScale • (readForm u x - readForm v x) := by
      simp only [readForm,map_smul,map_sub]
    have hd (w : Bidegree.Field (Scalar U) n) : dc (direction U) w =
        dcScale • (derivative (direction U) .hol w - derivative (direction U) .anti w) := rfl
    rw [hd,he,read_hol f a hx,read_anti f a hx,
      map_smul,map_sub,map_mul,map_mul,turn_dz,turn_dbar,neg_smul,neg_mul,sub_neg_eq_add,
      ← add_mul,← smul_add,← map_add,real_split f hx,smul_mul_assoc,smul_smul,smul_smul,
      hs,one_smul]
    refine (scalar_times f hx _).localize (Eventually.of_forall fun z => ?_)
    change _ = pull (Connection.J (H n)) (readForm (f ⊗ₜ[ℂ] a) z)
    simp only [readForm,evaluate_basic,map_smul]
  | add u v hu hv =>
    have ha (a b : Bidegree.Field (Scalar U) n) : readForm (a+b) = readForm a + readForm b := by
      funext y; simp only [readForm,map_add,Pi.add_apply]
    simp only [map_add,ha,Pi.add_apply,smul_add]
    exact hu.sum hv

/-- Naturality of the real derivative, including sums of different degrees. -/
theorem pull_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {y : E} {f : E → H n}
    (hf : ContDiffAt ℝ ∞ f y) {a : H n → Total (H n)} {b : Total (H n)}
    (ha : GermD (f y) a b) :
    GermD y (fun u => pull (fderiv ℝ f u) (a (f u))) (pull (fderiv ℝ f y) b) := by
  induction ha with
  | @single p g hg =>
    have he := GermD.single (ANNS.FormPullback.pullback_contDiffAt f g hf hg)
    unfold ANNS.FormPullback.pullback at he
    rw [extDeriv_pullback (hg.differentiableAt (by simp)) hf (by simp)] at he
    simp only [Function.comp_apply,pull_put]
    exact he
  | sum _ _ h k =>
    simp only [Pi.add_apply,map_add]
    exact h.sum k
  | localize _ he h =>
    refine h.localize ?_
    filter_upwards [hf.continuousAt.eventually he] with z hz
    rw [show _ = _ from hz]

end DivisorNeighborhoods.Trace.PL.ChartTest
