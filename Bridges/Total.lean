module

public import ANNS.ChapterI.ScalarWedgeIdentities
public import ANNS.ChapterI.ExteriorProductOne
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Tactic.Ring

/-!
# Total exterior algebra of ANNS scalar forms

This packages the actual shuffle products of ANNS as multiplication in a
single ring. The degree changes in associativity and graded symmetry are
transported by the corresponding equivalences of finite index types.
-/

@[expose] public section
noncomputable section
open scoped DirectSum
open ANNS.ScalarExteriorProduct
namespace DivisorNeighborhoods.Exterior

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

abbrev Piece (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) :=
  E [⋀^Fin p]→L[ℝ] ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q r : ℕ}

/-- The scalar zero-form. -/
def scalar (z : ℂ) : Piece E 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) z

theorem wedge_scalar (a : Piece E p) (z : ℂ) : wedge a (scalar z) = z • a := by
  have h := ANNS.ExteriorProduct.wedgeFin_zero_right (LinearMap.mul ℝ ℂ) a.toAlternatingMap z
  apply ContinuousAlternatingMap.ext
  intro v
  change (wedge a (scalar z)).toAlternatingMap v = z * a v
  rw [wedge_eq_algebraic, mul_comm]
  exact congrArg (fun f => f v) h

private theorem grade_eq {a : Piece E p} {b : Piece E q} (h : p = q)
    (he : ∀ v, a v = b (v ∘ finCongr h.symm)) :
    GradedMonoid.mk (A := Piece E) p a = GradedMonoid.mk q b := by
  subst q
  exact congrArg (GradedMonoid.mk p) (ContinuousAlternatingMap.ext fun v => he v)

private theorem scalar_left (z : ℂ) (a : Piece E p) :
    GradedMonoid.mk (A := Piece E) _ (wedge (scalar z) a) = GradedMonoid.mk p (z • a) := by
  apply grade_eq (Nat.zero_add p)
  intro v
  rw [wedge_comm, wedge_scalar, zero_mul, pow_zero, one_mul]
  rfl

instance pieceOne : GradedMonoid.GOne (Piece E) := ⟨scalar 1⟩
instance pieceMul : GradedMonoid.GMul (Piece E) := ⟨wedge⟩

variable [FiniteDimensional ℝ E]

instance pieceRing : DirectSum.GRing (Piece E) where
  mul_zero a := map_zero (wedgeCLM a)
  zero_mul b := by
    change wedgeCLM (0 : Piece E _) b = 0
    rw [map_zero]; rfl
  mul_add a b c := map_add (wedgeCLM a) b c
  add_mul a b c := by
    change wedgeCLM (a + b) c = _
    rw [map_add]; rfl
  one_mul := by
    rintro ⟨p,a⟩
    change GradedMonoid.mk (A := Piece E) _ (wedge (scalar 1) a) = GradedMonoid.mk p a
    rw [scalar_left, one_smul]
  mul_one := by
    rintro ⟨p,a⟩
    change GradedMonoid.mk (A := Piece E) _ (wedge a (scalar 1)) = _
    rw [wedge_scalar, one_smul]
    rfl
  mul_assoc := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
    exact grade_eq (Nat.add_assoc i j k) (wedge_assoc a b c)
  natCast n := scalar n
  natCast_zero := by ext; simp [scalar]
  natCast_succ n := by ext; simp [scalar]; rfl
  intCast z := scalar z
  intCast_ofNat n := by rw [Int.cast_natCast]
  intCast_negSucc_ofNat n := by ext; simp [scalar]

instance pieceAlgebra : DirectSum.GAlgebra ℂ (Piece E) where
  toFun := { toFun := scalar, map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one := rfl
  map_mul z w := by
    change GradedMonoid.mk (A := Piece E) _ (scalar (z * w)) =
      GradedMonoid.mk (A := Piece E) _ (wedge (scalar z) (scalar w))
    rw [wedge_scalar, mul_comm]
    rfl
  commutes := by
    rintro z ⟨p,a⟩
    change GradedMonoid.mk (A := Piece E) _ (wedge (scalar z) a) =
      GradedMonoid.mk (A := Piece E) _ (wedge a (scalar z))
    rw [wedge_scalar]
    exact scalar_left z a
  smul_def := by
    rintro z ⟨p,a⟩
    exact (scalar_left z a).symm

abbrev Total (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ⨁ p : ℕ, Piece E p

/-- Include a homogeneous form into the total algebra. -/
def put : Piece E p →ₗ[ℂ] Total E := DirectSum.lof ℂ ℕ (Piece E) p

omit [FiniteDimensional ℝ E] in
theorem put_injective : Function.Injective (put (E := E) (p := p)) :=
  DirectSum.of_injective (β := Piece E) p

theorem put_mul (a : Piece E p) (b : Piece E q) :
    put a * put b = put (wedge a b) :=
  DirectSum.of_mul_of (A := Piece E) a b

theorem put_scalar (z : ℂ) : put (scalar (E := E) z) = (algebraMap ℂ (Total E) : ℂ →+* Total E) z := rfl

theorem swap (a : Piece E p) (b : Piece E q) :
    put a * put b = ((-1 : ℂ) ^ (p * q)) • (put b * put a) := by
  rw [put_mul, put_mul, ← map_smul]
  exact DirectSum.of_eq_of_gradedMonoid_eq (grade_eq (Nat.add_comm p q) (wedge_comm a b))

theorem two_commute (a : Piece E 2) (b : Piece E q) : Commute (put a) (put b) := by
  unfold Commute SemiconjBy
  rw [swap, pow_mul]
  norm_num

theorem one_swap (a b : Piece E 1) : put a * put b = -(put b * put a) := by
  rw [swap, one_mul, pow_one]
  exact neg_one_smul ℂ (put b * put a : Total E)

theorem one_sq (a : Piece E 1) : put a * put a = 0 := by
  have he := one_swap a a
  have h : (2 : ℂ) • (put a * put a) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem wedge_one_one (a b : Piece E 1) (v w : E) :
    wedge a b ![v,w] = a ![v] * b ![w] - a ![w] * b ![v] := by
  rw [wedge_one_apply]
  have hr : Fin.removeNth (1 : Fin 2) ![v,w] = ![v] := by
    funext i
    fin_cases i
    rfl
  have hs (z : E) : (fun _ : Fin 1 => z) = ![z] := by
    funext i
    fin_cases i
    rfl
  simp [Fin.sum_univ_two, oneToLinear_apply, hr, hs]
  ring

end DivisorNeighborhoods.Exterior
