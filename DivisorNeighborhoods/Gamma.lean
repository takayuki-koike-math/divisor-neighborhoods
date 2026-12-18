module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.WithTop

/-!
# The elliptic-curve example (v7, §3)

The parameter space is the complex unit circle. We prove that no positive iterate of
the quadratic holonomy is the identity germ, and prove the Baire category selection
of non-torsion parameters. The final implication separates the geometric inputs
about suspensions and plurisubharmonic functions from these arguments.
-/

@[expose] public section

noncomputable section

open Set Filter Real Polynomial
open scoped Topology

namespace DivisorNeighborhoods.Gamma

/-- The holonomy map in §3. -/
def holonomy (z : Circle) (w : ℂ) : ℂ := (z : ℂ) * w + w ^ 2

@[simp] theorem holonomy_zero (z : Circle) : holonomy z 0 = 0 := by simp [holonomy]

/-- The multiplier at the fixed point is precisely the circle parameter. -/
theorem holonomy_multiplier (z : Circle) : HasDerivAt (holonomy z) (z : ℂ) 0 := by
  simpa [holonomy] using!
    (((hasDerivAt_id' (0 : ℂ)).const_mul (z : ℂ)).add ((hasDerivAt_id' (0 : ℂ)).pow 2))

/-- A polynomial representative of the holonomy. -/
def quadratic (z : Circle) : ℂ[X] := C (z : ℂ) * X + X ^ 2

@[simp] theorem quadratic_eval (z : Circle) (w : ℂ) :
    (quadratic z).eval w = holonomy z w := by simp [quadratic, holonomy]

theorem quadratic_degree (z : Circle) : (quadratic z).natDegree = 2 := by
  unfold quadratic
  rw [natDegree_add_eq_right_of_natDegree_lt]
  · simp
  · simp [natDegree_C_mul z.coe_ne_zero]

/-- Polynomial representing the `m`-fold iterate, including the identity at zero. -/
def iteratePoly (z : Circle) (m : ℕ) : ℂ[X] := ((quadratic z).comp)^[m] X

theorem iteratePoly_eval (z : Circle) (m : ℕ) (w : ℂ) :
    (iteratePoly z m).eval w = (holonomy z)^[m] w := by
  induction m with
  | zero => simp [iteratePoly]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [iteratePoly, Function.iterate_succ_apply', eval_comp, quadratic_eval]

/-- v7, Lemma 3.1. The degree of the iterate is exactly `2 ^ m`. -/
theorem iteratePoly_degree (z : Circle) (m : ℕ) :
    (iteratePoly z m).natDegree = 2 ^ m := by
  rw [iteratePoly, natDegree_iterate_comp, quadratic_degree, natDegree_X, mul_one]

/-- v7, Lemma 3.1. A positive iterate cannot agree with the identity on any
neighborhood of zero. Equality of germs would imply equality of polynomials. -/
theorem iterate_ne_id_germ (z : Circle) (m : ℕ) (hm : 0 < m) :
    ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id) := by
  intro h
  have heq : iteratePoly z m = X := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds 0
    filter_upwards [h] with w hw
    change (iteratePoly z m).eval w = (X : ℂ[X]).eval w
    rw [iteratePoly_eval, eval_X]
    exact hw
  have hdeg := iteratePoly_degree z m
  rw [heq, natDegree_X] at hdeg
  exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hm.ne').ne hdeg

/-- Parameters at which the linear part is torsion. -/
def RootParameter (z : Circle) : Prop := ∃ k : ℕ, 0 < k ∧ z ^ k = 1

/-- Write the angle in turns, so rational values give the roots of unity. -/
def turn (x : ℝ) : Circle := Circle.exp (x * (2 * π))

theorem continuous_turn : Continuous turn :=
  Circle.exp.continuous.comp (continuous_id.mul continuous_const)

theorem surjective_turn : Function.Surjective turn := by
  intro z
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  exact ⟨x / (2 * π), by rw [turn, div_mul_cancel₀ _ (by positivity)]⟩

theorem turn_pow_eq_one_iff (x : ℝ) (k : ℕ) :
    turn x ^ k = 1 ↔ ∃ n : ℤ, (k : ℝ) * x = n := by
  rw [turn, ← Circle.exp_natCast_mul, Circle.exp_eq_one, ← mul_assoc]
  exact exists_congr fun _ => mul_left_inj' (by positivity : 2 * π ≠ 0)

/-- v7, Lemma 3.1. Roots of unity form a dense subset of the circle. -/
theorem dense_rootParameters : Dense {z : Circle | RootParameter z} := by
  have hq : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  refine (surjective_turn.denseRange.dense_image continuous_turn hq).mono ?_
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  refine ⟨q.den, q.den_pos, (turn_pow_eq_one_iff _ _).mpr ⟨q.num, ?_⟩⟩
  rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

/-- Irrational angles give a dense set avoiding every root of unity at once. -/
theorem dense_nonroots : Dense {z : Circle | ¬ RootParameter z} := by
  refine (surjective_turn.denseRange.dense_image continuous_turn dense_irrational).mono ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨k, hk, hpow⟩
  obtain ⟨n, hn⟩ := (turn_pow_eq_one_iff _ _).mp hpow
  exact ((show Irrational x from hx).natCast_mul hk.ne').ne_int n hn

/-- v7, proof of Theorem 1.2. Simultaneously meet every open size condition
containing the roots of unity and avoid all roots of unity. -/
theorem dense_goodParameters (G : ℕ → Set Circle) (ho : ∀ j, IsOpen (G j))
    (hr : ∀ j z, RootParameter z → z ∈ G j) :
    Dense {z : Circle | (∀ j, z ∈ G j) ∧ ¬ RootParameter z} := by
  let A : ℕ → Set Circle := fun j => G j ∩ {z : Circle | z ^ (j + 1) ≠ 1}
  have hAo : ∀ j, IsOpen (A j) := fun j =>
    (ho j).inter (isOpen_ne_fun (continuous_id.pow (j + 1)) continuous_const)
  have hAd : ∀ j, Dense (A j) := by
    intro j
    refine Dense.inter_of_isOpen_left (dense_rootParameters.mono fun z hz => hr j z hz)
      (dense_nonroots.mono ?_) (ho j)
    exact fun _ hz he => hz ⟨j + 1, j.succ_pos, he⟩
  refine (dense_iInter_of_isOpen hAo hAd).mono fun z hz => ?_
  have hall := mem_iInter.mp hz
  refine ⟨fun j => (hall j).1, ?_⟩
  rintro ⟨_ | j, hpos, heq⟩
  · exact (lt_irrefl 0) hpos
  · exact (hall j).2 heq

section Tubes

variable {M : Type*} [TopologicalSpace M]

/-- `tube ρ j` is the tube `T_{λ,j+1}` of §3. The squared radius `ρ` is
the squared norm of the canonical section restricted to a single fiber. -/
def tube (ρ : M → ℝ) (j : ℕ) : Set M := {x | ρ x < (1 / 2 : ℝ) ^ (j + 1)}

theorem tube_isOpen {ρ : M → ℝ} (h : Continuous ρ) (j : ℕ) :
    IsOpen (tube ρ j) := isOpen_lt h continuous_const

omit [TopologicalSpace M] in
theorem zeroSet_subset_tube (ρ : M → ℝ) (j : ℕ) : {x | ρ x = 0} ⊆ tube ρ j := by
  intro x hx
  change ρ x < (1 / 2 : ℝ) ^ (j + 1)
  rw [show ρ x = 0 from hx]
  exact pow_pos (by norm_num) _

/-- The compact unit sublevel controls all the smaller tubes. Minimizing the
radius away from a prescribed neighborhood gives the required size. -/
theorem exists_tube_subset {ρ : M → ℝ} (hc : Continuous ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hk : IsCompact {x | ρ x ≤ 1}) {V : Set M} (ho : IsOpen V)
    (hv : {x | ρ x = 0} ⊆ V) : ∃ j : ℕ, tube ρ j ⊆ V := by
  by_cases h : ({x | ρ x ≤ 1} \ V).Nonempty
  · obtain ⟨a, ha, hmin⟩ := (hk.diff ho).exists_isMinOn h hc.continuousOn
    have ha0 : 0 < ρ a :=
      (hn a).lt_of_ne fun he => ha.2 (hv he.symm)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ha0 (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨j, fun x hx => ?_⟩
    have hx' : ρ x < ρ a :=
      lt_trans (show ρ x < (1 / 2 : ℝ) ^ (j + 1) from hx)
        (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ) hj)
    by_contra hxv
    exact hx'.not_ge (hmin (show x ∈ {x | ρ x ≤ 1} \ V from ⟨hx'.le.trans ha.1, hxv⟩))
  · refine ⟨0, fun x hx => ?_⟩
    by_contra hxv
    exact h ⟨x, le_trans (le_of_lt (show ρ x < (1 / 2 : ℝ) ^ (0 + 1 : ℕ) from hx))
      (by norm_num), hxv⟩

/-- A relatively compact domain around the zero set. `strong` supplies the
smoothness and strict Levi negativity of its boundary. -/
structure Candidate (ρ : M → ℝ) (strong : Set M → Prop) (U : Set M) : Prop where
  isOpen : IsOpen U
  connected : IsConnected U
  contains : {x | ρ x = 0} ⊆ U
  compact : IsCompact (closure U)
  boundaryConnected : IsConnected (frontier U)
  boundaryCondition : strong U

/-- The neighborhood-basis assertion of v7, Theorem 1.2(2). -/
def HasBasis (ρ : M → ℝ) (strong : Set M → Prop) : Prop :=
  ∀ V : Set M, IsOpen V → {x | ρ x = 0} ⊆ V →
    ∃ U, Candidate ρ strong U ∧ closure U ⊆ V

end Tubes

section Family

variable {F : Circle → Type*} [∀ z, TopologicalSpace (F z)]
  (ρ : ∀ z, F z → ℝ) (strong : ∀ z, Set (F z) → Prop)

/-- v7, equation (3.2), with `j` starting at zero. -/
def goodSet (j : ℕ) : Set Circle :=
  {z | ∃ U, Candidate (ρ z) (strong z) U ∧ closure U ⊆ tube (ρ z) j}

/-- Geometric transport input. The maps are used only near the center parameter
and the compact closure of one domain. In particular they need not identify the
whole fibers. The size condition is *not* assumed to persist. -/
def Transport : Prop :=
  ∀ z U, Candidate (ρ z) (strong z) U →
    ∃ T : ∀ y : Circle, F z → F y,
      (∀ x ∈ closure U, T z x = x) ∧
      (∀ x ∈ closure U, ContinuousAt (fun p : Circle × F z => ρ p.1 (T p.1 p.2)) (z, x)) ∧
      ∀ᶠ y in 𝓝 z, Candidate (ρ y) (strong y) (T y '' U) ∧
        closure (T y '' U) ⊆ T y '' closure U

/-- v7, Lemma 3.1, openness. Compactness upgrades continuity at each point of
the transported closure to a uniform strict size bound for nearby parameters. -/
theorem isOpen_goodSet (ht : Transport ρ strong) (j : ℕ) :
    IsOpen (goodSet ρ strong j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨U, hU, hsub⟩
  obtain ⟨T, hid, hcont, hT⟩ := ht z U hU
  have hsize : ∀ᶠ y in 𝓝 z, ∀ x ∈ closure U, T y x ∈ tube (ρ y) j := by
    refine hU.compact.eventually_forall_of_forall_eventually fun x hx => ?_
    have hlt : ρ z (T z x) < (1 / 2 : ℝ) ^ (j + 1) := by
      rw [hid x hx]
      exact hsub hx
    exact (hcont x hx).eventually (gt_mem_nhds hlt)
  filter_upwards [hT, hsize] with y hy hs
  refine ⟨T y '' U, hy.1, hy.2.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hs x hx

/-- The family of countably many tube conditions recovers the quantifier over
*all* open neighborhoods of the curve. -/
theorem hasBasis_iff_mem_goodSet (z : Circle) (hc : Continuous (ρ z))
    (hn : ∀ x, 0 ≤ ρ z x) (hk : IsCompact {x | ρ z x ≤ 1}) :
    HasBasis (ρ z) (strong z) ↔ ∀ j, z ∈ goodSet ρ strong j := by
  constructor
  · exact fun h j => h _ (tube_isOpen hc j) (zeroSet_subset_tube _ _)
  · intro h V ho hv
    obtain ⟨j, hj⟩ := exists_tube_subset hc hn hk ho hv
    obtain ⟨U, hu, hs⟩ := h j
    exact ⟨U, hu, hs.trans hj⟩

/-- v7, Lemma 3.1 and the first part of Theorem 1.2. A basis at torsion
parameters and geometric transport give a basis at a dense set of non-torsion
parameters. There is no a priori assumption about these latter fibers. -/
theorem dense_nonroot_basis (hc : ∀ z, Continuous (ρ z))
    (hn : ∀ z x, 0 ≤ ρ z x) (hk : ∀ z, IsCompact {x | ρ z x ≤ 1})
    (ht : Transport ρ strong)
    (hr : ∀ z, RootParameter z → HasBasis (ρ z) (strong z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ HasBasis (ρ z) (strong z)} := by
  have hb := fun z => hasBasis_iff_mem_goodSet ρ strong z (hc z) (hn z) (hk z)
  refine (dense_goodParameters _ (isOpen_goodSet ρ strong ht)
    (fun j z h => (hb z).mp (hr z h) j)).mono ?_
  exact fun z hz => ⟨hz.2, (hb z).mpr hz.1⟩

end Family

/-- Local holomorphic conjugacy to the linear part, in a coordinate fixing zero. -/
def Linearizable (z : Circle) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), g (holonomy z w) = (z : ℂ) * g w

/-- The precise bound in Theorem 1.2(3). `pshOn S Φ` supplies the PSH condition
on a set `S` disjoint from the curve. The value at the curve can initially be
`⊤`, and continuity is required only on the prescribed open neighborhood. -/
def BoundedPSH {M : Type*} [TopologicalSpace M] (ρ : M → ℝ)
    (pshOn : Set M → (M → WithTop ℝ) → Prop) : Prop :=
  ∀ V : Set M, IsOpen V → {x | ρ x = 0} ⊆ V →
    ∀ Φ : M → WithTop ℝ, ContinuousOn Φ V → pshOn (V \ {x | ρ x = 0}) Φ →
      ∃ W : Set M, IsOpen W ∧ {x | ρ x = 0} ⊆ W ∧ W ⊆ V ∧
        ∃ b : ℝ, ∀ x ∈ W, Φ x ≤ (b : WithTop ℝ)

/-- A continuous extension taking `⊤` even at one point of the curve
contradicts the bound in Theorem 1.2(3). -/
theorem BoundedPSH.ne_top {M : Type*} [TopologicalSpace M] {ρ : M → ℝ}
    {pshOn : Set M → (M → WithTop ℝ) → Prop} (h : BoundedPSH ρ pshOn)
    {V : Set M} (ho : IsOpen V) (hv : {x | ρ x = 0} ⊆ V)
    {Φ : M → WithTop ℝ} (hc : ContinuousOn Φ V) (hp : pshOn (V \ {x | ρ x = 0}) Φ)
    {x : M} (hx : ρ x = 0) : Φ x ≠ ⊤ := by
  obtain ⟨W, _, hw, _, b, hb⟩ := h V ho hv Φ hc hp
  exact ((hb x (hw hx)).trans_lt (WithTop.coe_lt_top b)).ne

/-- Ueda's class (γ) in the degree-zero setting, with the two geometric
predicates for finite type and local unitary flatness left explicit. -/
def ClassGamma (finiteType flat : Circle → Prop) (z : Circle) : Prop :=
  ¬ finiteType z ∧ ¬ flat z

section Theorem

variable {F : Circle → Type*} [∀ z, TopologicalSpace (F z)]
  (ρ : ∀ z, F z → ℝ) (strong : ∀ z, Set (F z) → Prop)
  (finiteType flat : Circle → Prop) (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)

/-- v7, Theorem 1.2, conditional on the geometric inputs. The suspension is
represented by its fibers, radii and geometric predicates. The two finite-type
inputs are Koike–Ogawa 1.2(i) and Ueda's construction with connected boundary.
The remaining inputs record infinite type for a non-torsion normal bundle,
Ueda's exclusion of strongly pseudoconcave domains in a flat neighborhood,
and the implications of Koike–Ogawa 1.2(iii) and 1.5 for this suspension.

This proves the selection and deduction for any such family. Constructing the
complex surfaces and verifying those geometric inputs is a separate obligation. -/
theorem dense_gamma_parameters (hc : ∀ z, Continuous (ρ z))
    (hn : ∀ z x, 0 ≤ ρ z x) (hk : ∀ z, IsCompact {x | ρ z x ≤ 1})
    (ht : Transport ρ strong)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → HasBasis (ρ z) (strong z))
    (hInfinite : ∀ z, ¬ RootParameter z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ {x | ρ z x = 0} ⊆ V ∧
      ∀ U, Candidate (ρ z) (strong z) U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (ρ z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ClassGamma finiteType flat z ∧
      HasBasis (ρ z) (strong z) ∧ BoundedPSH (ρ z) (pshOn z)} := by
  have hr : ∀ z, RootParameter z → HasBasis (ρ z) (strong z) :=
    fun z hz => hUeda z (hFinite z (holonomy_zero z) (holonomy_multiplier z) hz
      (iterate_ne_id_germ z))
  refine (dense_nonroot_basis ρ strong hc hn hk ht hr).mono ?_
  rintro z ⟨hz, hb⟩
  have hnf : ¬ flat z := by
    intro hf
    obtain ⟨V, ho, hv, hno⟩ := hFlat z hf
    obtain ⟨U, hu, hs⟩ := hb V ho hv
    exact hno U hu hs
  have hγ : ClassGamma finiteType flat z := ⟨hInfinite z hz, hnf⟩
  obtain ⟨hirr, hnl⟩ := hKOiii z hγ
  exact ⟨hz, hγ, hb, hKO z hirr hnl⟩

end Theorem

end DivisorNeighborhoods.Gamma
