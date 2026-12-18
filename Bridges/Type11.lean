module

public import Bridges.Hermitian

/-!
# Recovering the ANNS Hermitian matrix of a real (1,1)-form

The sign convention is H(v,w) = α(v,iw) − i α(v,w). In particular
H(v,v) = α(v,iv). No distinguished eigenvectors are part of the input.
-/

@[expose] public section
noncomputable section
open ANNS.HermitianSignature
open Matrix Complex
open scoped ComplexConjugate
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flip (a : Piece E 2) (v w : E) : a ![w,v] = -a ![v,w] := by
  have h := a.toAlternatingMap.map_swap ![v,w] (show (0 : Fin 2) ≠ 1 by decide)
  have he : ![v,w] ∘ Equiv.swap 0 1 = ![w,v] := by funext i; fin_cases i <;> simp
  rw [he] at h
  exact h

theorem add_left (a : Piece E 2) (v w y : E) :
    a ![v+w,y] = a ![v,y] + a ![w,y] := by
  have he (u : E) : Function.update ![v,y] 0 u = ![u,y] := by
    funext i; fin_cases i <;> simp
  simpa only [he] using a.map_update_add ![v,y] 0 v w

theorem real_left (a : Piece E 2) (r : ℝ) (v y : E) :
    a ![r • v,y] = (r : ℂ) * a ![v,y] := by
  have he (u : E) : Function.update ![v,y] 0 u = ![u,y] := by
    funext i; fin_cases i <;> simp
  simpa only [he, Complex.real_smul] using a.map_update_smul ![v,y] 0 r v

theorem neg_left (a : Piece E 2) (v y : E) : a ![-v,y] = -a ![v,y] := by
  simpa using real_left a (-1) v y

variable [NormedSpace ℂ E]

/-- Reality and invariance under the complex structure. -/
structure Real11 (a : Piece E 2) : Prop where
  real : ∀ v w, (a ![v,w]).im = 0
  invariant : ∀ v w, a ![I • v, I • w] = a ![v,w]

namespace Real11
variable {a : Piece E 2} (h : Real11 a)

include h in
theorem right_I (v w : E) : a ![v,I • w] = -a ![I • v,w] := by
  rw [← h.invariant v (I • w), smul_smul, I_mul_I, neg_one_smul, flip a (-w) (I • v),
    neg_left, flip a (I • v) w, neg_neg]

def polar (a : Piece E 2) (v w : E) : ℂ := a ![v,I • w] - I * a ![v,w]

include h in
theorem polar_star (v w : E) : star (polar a v w) = polar a w v := by
  have hr (v w : E) : star (a ![v,w]) = a ![v,w] := by
    apply Complex.ext <;> simp [h.real]
  rw [polar,polar,star_sub,star_mul,hr,hr,h.right_I v w,flip a w (I • v),neg_neg,flip a v w,
    Complex.star_def, Complex.conj_I]
  ring

theorem polar_add (a : Piece E 2) (v w y : E) :
    polar a (v+w) y = polar a v y + polar a w y := by
  simp only [polar,add_left]; ring

theorem polar_real (a : Piece E 2) (z : ℝ) (v w : E) :
    polar a (z • v) w = (z : ℂ) * polar a v w := by
  simp only [polar,real_left]; ring

include h in
theorem polar_I (v w : E) : polar a (I • v) w = I * polar a v w := by
  rw [polar,polar,h.invariant, h.right_I v w, mul_sub, ← mul_assoc I I, I_mul_I]
  ring

variable [IsScalarTower ℝ ℂ E]

include h in
theorem polar_smul (z : ℂ) (v w : E) : polar a (z • v) w = z * polar a v w := by
  have he : z • v = z.re • v + z.im • (I • v) := by
    have hr (t : ℝ) (u : E) : (t : ℂ) • u = t • u := IsScalarTower.algebraMap_smul ℂ t u
    rw [← hr, ← hr, smul_smul, ← add_smul, Complex.re_add_im]
  rw [he,polar_add,polar_real,polar_real,h.polar_I,← mul_assoc,← add_mul,Complex.re_add_im]

def hermitian (h : Real11 a) : Form E where
  toFun v := {
    toFun := polar a v
    map_add' := fun x y => by rw [← h.polar_star (x+y), polar_add, star_add,
      h.polar_star, h.polar_star]
    map_smul' := fun z x => by
      rw [← h.polar_star (z • x), h.polar_smul, star_mul, h.polar_star, mul_comm]
      rfl }
  map_add' v w := LinearMap.ext fun y => polar_add a v w y
  map_smul' z v := LinearMap.ext fun w => h.polar_smul z v w

variable [Fintype ι] [DecidableEq ι] (b : E ≃ₗ[ℂ] (ι → ℂ))

def matrix (h : Real11 a) := formMatrix (Module.Basis.ofEquivFun b) h.hermitian

omit [DecidableEq ι] in
theorem herm (h : Real11 a) : (h.matrix b).IsHermitian :=
  formMatrix_isHermitian _ _ (fun v w => h.polar_star v w)

variable [FiniteDimensional ℝ E]

omit [DecidableEq ι] in
/-- Any real invariant alternating form agrees with the matrix wedge
expansion in *every* complex coordinate frame. -/
theorem recover (h : Real11 a) : form b (h.matrix b) = a := by
  apply ext₂
  intro v w
  rw [form_apply b (h.herm b)]
  have he : polar a v w = matrixForm (h.matrix b) (b v) (b w) := by
    simpa only [matrix,hermitian,LinearMap.coe_mk,AddHom.coe_mk,Module.Basis.ofEquivFun_repr_apply] using
      form_eq_matrixForm (Module.Basis.ofEquivFun b) h.hermitian v w
  rw [← he,polar,sub_im,I_mul_im,h.real,zero_sub,neg_neg]
  exact Complex.ext rfl (h.real _ _).symm

theorem diagonal (h : Real11 a) (i : ι) : (h.matrix b) i i =
    ((thetaEntry a (axis b i)) : ℂ) := by
  have he := entry b (h.herm b) i
  rw [h.recover] at he
  rw [← he]
  exact Complex.ext rfl (h.real _ _)

def values (h : Real11 a) := (h.herm b).eigenvalues

omit [FiniteDimensional ℝ E] in
theorem rank (h : Real11 a) : Growth.leviRank (h.values b) = (h.matrix b).rank := by
  rw [(h.herm b).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rfl

theorem normal (h : Real11 a) :
    a = form (spectral b (h.herm b)) (Matrix.diagonal (fun i => (h.values b i : ℂ))) :=
  (h.recover b).symm.trans (form_spectral b (h.herm b))

theorem eigen_line (h : Real11 a) (i : ι) :
    thetaEntry a (axis (spectral b (h.herm b)) i) = h.values b i := by
  let c := spectral b (h.herm b)
  have hd : (Matrix.diagonal (fun i => (h.values b i : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp [Pi.star_apply])
  have he := entry c hd i
  rw [← h.normal b, Matrix.diagonal_apply_eq] at he
  exact congrArg Complex.re he

theorem values_nonneg (h : Real11 a) (hp : ∀ v, 0 ≤ thetaEntry a v) (i : ι) :
    0 ≤ h.values b i := (h.eigen_line b i) ▸ hp _

end Real11
end DivisorNeighborhoods.Kahler
