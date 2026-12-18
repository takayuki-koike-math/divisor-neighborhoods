module

public import DivisorNeighborhoods.Collar
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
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

section UedaLevels

variable {M : Type*} [TopologicalSpace M] {ρ : M → ℝ} {strong : Set M → Prop}

/-- The superlevel neighborhood used on lines 922–925, taken entirely
inside the normal coordinate neighborhood. -/
def superlevel (Y W : Set M) (Φ : M → ℝ) (c : ℝ) : Set M :=
  Y ∪ {x ∈ W \ Y | c < Φ x}

/-- The normal coordinates of lines 916–921, including the zero section.
Here ψ denotes the smooth extension of Φ^(-1/ℓ). Only its continuity
and the formula for its values are needed for the topological argument. -/
structure UedaChart (S : Type*) [TopologicalSpace S] (Y W : Set M)
    (Φ ψ : M → ℝ) (ℓ : ℕ) where
  radius : ℝ
  positive : 0 < radius
  point : ℝ → S → M
  lands : ∀ r ∈ Ioo 0 radius, ∀ u, point r u ∈ W \ Y
  covers : ∀ x ∈ W \ Y, ∃ r ∈ Ioo 0 radius, ∃ u, point r u = x
  local_equations : ∀ x ∈ W \ Y, ∃ (w : ℂ) (b : ℝ), 0 < b ∧
    Φ x = (‖w‖ ^ (2 * ℓ))⁻¹ * b ∧ ψ x = ‖w‖ ^ 2 * b ^ (-(ℓ : ℝ)⁻¹)
  openSet : IsOpen W
  contains : Y ⊆ W
  base : S → Y
  continuous_base : Continuous base
  open_base : IsOpenMap base
  fiber : ∀ b : Y, Circle ≃ₜ (base ⁻¹' {b})
  center : ∀ u, point 0 u = (base u).val
  continuous : ContinuousOn (fun q : ℝ × S => point q.1 q.2) (Ico 0 radius ×ˢ univ)
  extension : ContinuousOn ψ W
  zero : ∀ y ∈ Y, ψ y = 0
  squared : ∀ t ∈ Ioo 0 radius, ∀ u, ψ (point t u) = t ^ 2

namespace UedaChart

variable {S : Type*} [TopologicalSpace S] {Y W : Set M} {Φ ψ : M → ℝ} {ℓ : ℕ}
    (P : UedaChart S Y W Φ ψ ℓ)

include P

/-- Equations for Φ and its smooth inverse power in a local defining
coordinate imply the radial expression on each punctured ray. -/
theorem normal_form (hℓ : 0 < ℓ) (r : ℝ) (hr : r ∈ Ioo 0 P.radius) (u : S) :
    Φ (P.point r u) = (r ^ (2 * ℓ))⁻¹ := by
  obtain ⟨w, b, hb, hΦ, hψ⟩ := P.local_equations _ (P.lands r hr u)
  exact hΦ.trans (Collar.radial_identity w hb hℓ ((P.squared r hr u).symm.trans hψ))

def toPolarChart (hℓ : 0 < ℓ) : Collar.PolarChart S (W \ Y) Φ ℓ where
  radius := P.radius
  positive := P.positive
  point := P.point
  continuous_slice := by
    intro r hr
    have hf : Continuous (fun u : S => (r,u)) := continuous_const.prodMk continuous_id
    exact P.continuous.comp_continuous hf (fun _ => ⟨⟨hr.1.le, hr.2⟩, trivial⟩)
  lands := P.lands
  covers := P.covers
  normal_form := P.normal_form hℓ

/-- The defining function c − Φ cuts out exactly an open disk bundle. -/
theorem superlevel_eq (hℓ : 0 < ℓ) {r : ℝ} (hr : 0 < r) :
    superlevel Y W Φ ((r ^ (2 * ℓ))⁻¹) = W ∩ ψ ⁻¹' Iio (r ^ 2) := by
  have he (x : M) (hx : x ∈ W \ Y) : (r ^ (2 * ℓ))⁻¹ < Φ x ↔ ψ x < r ^ 2 := by
    obtain ⟨t, ht, u, rfl⟩ := P.covers x hx
    rw [P.normal_form hℓ t ht, P.squared t ht, inv_lt_inv₀ (pow_pos hr _) (pow_pos ht.1 _),
      pow_lt_pow_iff_left₀ ht.1.le hr.le (Nat.mul_pos (by decide : 0 < 2) hℓ).ne',
      pow_lt_pow_iff_left₀ ht.1.le hr.le (by decide : 2 ≠ 0)]
  ext x
  constructor
  · rintro (hx | ⟨hx, hv⟩)
    · exact ⟨P.contains hx, (P.zero x hx).trans_lt (pow_pos hr _)⟩
    · exact ⟨hx.1, (he x hx).mp hv⟩
  · rintro ⟨hx, hv⟩
    by_cases hy : x ∈ Y
    · exact Or.inl hy
    · exact Or.inr ⟨⟨hx, hy⟩, (he x ⟨hx, hy⟩).mpr hv⟩

/-- The punctured disk is filled out by the rays, and the zero section
is covered because every normal circle is nonempty. -/
theorem disk_eq {r : ℝ} (hr : r ∈ Ioo 0 P.radius) :
    W ∩ ψ ⁻¹' Iio (r ^ 2) =
      (fun q : ℝ × S => P.point q.1 q.2) '' (Ico 0 r ×ˢ univ) := by
  ext x
  constructor
  · rintro ⟨hx, hv⟩
    by_cases hy : x ∈ Y
    · let u := P.fiber ⟨x,hy⟩ 1
      exact ⟨(0,u.val), ⟨⟨le_rfl,hr.1⟩,trivial⟩,
        (P.center u.val).trans (congrArg Subtype.val (show P.base u.val = ⟨x,hy⟩ from u.property))⟩
    · obtain ⟨t, ht, u, rfl⟩ := P.covers x ⟨hx,hy⟩
      change ψ (P.point t u) < r ^ 2 at hv
      rw [P.squared t ht, pow_lt_pow_iff_left₀ ht.1.le hr.1.le (by decide : 2 ≠ 0)] at hv
      exact ⟨(t,u), ⟨⟨ht.1.le,hv⟩,trivial⟩,rfl⟩
  · rintro ⟨⟨t,u⟩, ⟨⟨ht,ht'⟩,_⟩,rfl⟩
    change P.point t u ∈ W ∧ ψ (P.point t u) < r ^ 2
    rcases ht.eq_or_lt with h | h
    · change 0 = t at h
      subst t
      rw [P.center, P.zero _ (P.base u).property]
      exact ⟨P.contains (P.base u).property, pow_pos hr.1 _⟩
    · have ht'' : t ∈ Ioo 0 P.radius := ⟨h,ht'.trans hr.2⟩
      rw [P.squared t ht'']
      exact ⟨(P.lands t ht'' u).1, pow_lt_pow_left₀ ht' ht (by decide : 2 ≠ 0)⟩

variable [CompactSpace S] [T2Space M]

/-- Compactness of the closed disk bundle gives the entire closure.
In particular no extra boundary component comes from the edge of W. -/
theorem closure_disk {r : ℝ} (hr : r ∈ Ioo 0 P.radius) :
    closure (W ∩ ψ ⁻¹' Iio (r ^ 2)) =
      (fun q : ℝ × S => P.point q.1 q.2) '' (Icc 0 r ×ˢ univ) := by
  rw [P.disk_eq hr]
  let f : ℝ × S → M := fun q => P.point q.1 q.2
  have hc : ContinuousOn f (Icc 0 r ×ˢ univ) :=
    P.continuous.mono fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_lt hr.2⟩, trivial⟩
  have hcl : closure (Ico 0 r ×ˢ (univ : Set S)) = Icc 0 r ×ˢ univ := by
    rw [closure_prod_eq, closure_Ico hr.1.ne, closure_univ]
  rw [← hcl]
  symm
  apply image_closure_of_isCompact
  · rw [hcl]
    exact isCompact_Icc.prod isCompact_univ
  · rw [hcl]
    exact hc

/-- At a fixed positive radius the boundary is exactly the corresponding
level of Φ. -/
theorem frontier_superlevel (hℓ : 0 < ℓ) {r : ℝ} (hr : r ∈ Ioo 0 P.radius) :
    frontier (superlevel Y W Φ ((r ^ (2 * ℓ))⁻¹)) =
      {x ∈ W \ Y | Φ x = (r ^ (2 * ℓ))⁻¹} := by
  rw [P.superlevel_eq hℓ hr.1, frontier,
    (P.extension.isOpen_inter_preimage P.openSet isOpen_Iio).interior_eq, P.closure_disk hr]
  ext x
  constructor
  · rintro ⟨⟨⟨t,u⟩, ⟨⟨ht,ht'⟩,_⟩,rfl⟩, hn⟩
    have heq : t = r := ht'.eq_or_lt.resolve_right fun hlt =>
      hn ((P.disk_eq hr).symm ▸ (show P.point t u ∈
        (fun q : ℝ × S => P.point q.1 q.2) '' (Ico 0 r ×ˢ univ) from
        ⟨(t,u), ⟨⟨ht,hlt⟩,trivial⟩,rfl⟩))
    subst t
    exact ⟨P.lands r hr u, P.normal_form hℓ r hr u⟩
  · rintro ⟨hx,he⟩
    obtain ⟨t, ht, u, rfl⟩ := P.covers x hx
    have htr : t = r := (pow_left_inj₀ ht.1.le hr.1.le
      (Nat.mul_pos (by decide : 0 < 2) hℓ).ne').mp
      (inv_injective ((P.normal_form hℓ t ht u).symm.trans he))
    subst t
    refine ⟨⟨(r,u), ⟨⟨hr.1.le, le_rfl⟩,trivial⟩,rfl⟩,fun h => ?_⟩
    exact (P.squared r hr u).not_lt h.2

end UedaChart

/-- The remaining geometric input for a regular level of Ueda's strictly
plurisubharmonic Φ. Near the boundary, c − Φ is a defining function. -/
def StrictLevels (Y W : Set M) (Φ : M → ℝ) (strong : Set M → Prop) : Prop :=
  ∀ᶠ c : ℝ in atTop, ∀ U : Set M,
    frontier U = {x ∈ W \ Y | Φ x = c} →
    (∀ x ∈ frontier U, ∀ᶠ y in 𝓝 x, y ∈ U ↔ c < Φ y) → strong U

/-- Lemma 3.1. Compactness of the circle bundle gives one sufficiently
small radius over the entire curve. The high level is connected by the
normal form, and the domain is the image of the corresponding disk. -/
theorem UedaChart.hasBasis [T2Space M] {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {W : Set M} {Φ ψ : M → ℝ} {ℓ : ℕ}
    (P : UedaChart S {x | ρ x = 0} W Φ ψ ℓ)
    (hℓ : 0 < ℓ) (hc : Continuous ρ) (hY : IsConnected {x | ρ x = 0})
    (hs : StrictLevels {x | ρ x = 0} W Φ strong) : HasBasis ρ strong := by
  let Y := {x | ρ x = 0}
  let _ : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY
  let _ := Collar.circleBundle_connected P.base P.continuous_base P.open_base P.fiber
  intro V ho hv
  let f : ℝ × S → M := fun q => P.point q.1 q.2
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set S), f (|t|,u) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have h0 : f (0,u) ∈ V := by
      change P.point 0 u ∈ V
      rw [P.center]
      exact hv (P.base u).property
    let a : ℝ × S → ℝ × S := fun q => (|q.1|, q.2)
    have ha : Continuous a := continuous_fst.abs.prodMk continuous_snd
    have hlim : Tendsto a (𝓝 (0,u)) (𝓝 (0,u)) := by
      simpa [a] using (ha.continuousAt (x := (0,u))).tendsto
    have hlim' : Tendsto a (𝓝 (0,u)) (𝓝[Ico 0 P.radius ×ˢ univ] (0,u)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
      filter_upwards [hlim.eventually ((isOpen_Iio.prod isOpen_univ).mem_nhds
        (show (0,u) ∈ Iio P.radius ×ˢ (univ : Set S) from ⟨P.positive, trivial⟩))] with q hq
      exact ⟨⟨abs_nonneg _, hq.1⟩, trivial⟩
    exact ((P.continuous (0,u) ⟨⟨le_rfl, P.positive⟩, trivial⟩).tendsto.comp hlim').eventually
      (ho.mem_nhds h0)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  let a := min δ P.radius
  have ha : 0 < a := lt_min hδ P.positive
  have hcon : ∀ᶠ c : ℝ in atTop, IsConnected {x ∈ W \ Y | Φ x = c} :=
    Collar.connected_high_levels P.base P.continuous_base P.open_base P.fiber (P.toPolarChart hℓ)
      hℓ (Subset.refl _) (subset_union_left (t := (∅ : Set M))) isCompact_empty (continuousOn_empty Φ)
  obtain ⟨c, hs', hlev, hlarge⟩ :=
    (hs.and (hcon.and (eventually_gt_atTop ((a ^ (2 * ℓ))⁻¹)))).exists
  obtain ⟨r, ⟨hrr, rfl⟩, _⟩ :=
    Collar.unique_radius (Nat.mul_pos (by decide : 0 < 2) hℓ).ne' ha hlarge
  have hr : r ∈ Ioo 0 P.radius := ⟨hrr.1, hrr.2.trans_le (min_le_right _ _)⟩
  have hrd : r < δ := hrr.2.trans_le (min_le_left _ _)
  let U := superlevel Y W Φ ((r ^ (2 * ℓ))⁻¹)
  have hfront : frontier U = {x ∈ W \ Y | Φ x = (r ^ (2 * ℓ))⁻¹} :=
    P.frontier_superlevel hℓ hr
  have hc' : ContinuousOn f (Icc 0 r ×ˢ univ) :=
    P.continuous.mono fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_lt hr.2⟩, trivial⟩
  have hcl : closure U = f '' (Icc 0 r ×ˢ univ) := by
    rw [show U = _ from P.superlevel_eq hℓ hr.1, P.closure_disk hr]
  refine ⟨U, ⟨?_, ?_, fun _ hx => Or.inl hx, ?_, hfront.symm ▸ hlev, hs' U hfront ?_⟩, ?_⟩
  · rw [show U = _ from P.superlevel_eq hℓ hr.1]
    exact P.extension.isOpen_inter_preimage P.openSet isOpen_Iio
  · rw [show U = _ from P.superlevel_eq hℓ hr.1, P.disk_eq hr]
    exact ((isConnected_Ico hr.1).prod isConnected_univ).image f
      (hc'.mono (prod_mono Ico_subset_Icc_self (Subset.refl _)))
  · rw [hcl]
    exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn hc'
  · intro x hx
    have hx' : x ∈ W \ Y := (hfront ▸ hx : x ∈ {x ∈ W \ Y | Φ x = (r ^ (2 * ℓ))⁻¹}).1
    have hclosed : IsClosed Y := isClosed_eq hc continuous_const
    filter_upwards [(P.openSet.sdiff hclosed).mem_nhds hx'] with y hy
    exact ⟨fun h => ((show y ∈ Y ∪ _ from h).resolve_left hy.2).2, fun h => Or.inr ⟨hy,h⟩⟩
  · rw [hcl]
    rintro _ ⟨⟨t,u⟩, ⟨⟨ht,ht'⟩,_⟩,rfl⟩
    have hball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht]
      exact ht'.trans_lt hrd
    simpa only [abs_of_nonneg (show 0 ≤ t from ht)] using hsub hball u trivial

/-- Input from Ueda's construction at a finite type parameter. The curve
is connected. Its unit normal bundle is compact, and we have the local
potential, the normal coordinates and the strict Levi sign of c − Φ. -/
def FiniteTypeData (ρ : M → ℝ) (strong : Set M → Prop) : Prop :=
  IsConnected {x | ρ x = 0} ∧ ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S)
    (W : Set M) (Φ ψ : M → ℝ) (ℓ : ℕ), 0 < ℓ ∧
      Nonempty (UedaChart S {x | ρ x = 0} W Φ ψ ℓ) ∧ StrictLevels {x | ρ x = 0} W Φ strong

theorem FiniteTypeData.hasBasis [T2Space M] (h : FiniteTypeData ρ strong) (hc : Continuous ρ) :
    HasBasis ρ strong := by
  obtain ⟨hY, S, t, k, W, Φ, ψ, ℓ, hℓ, ⟨P⟩, hs⟩ := h
  exact P.hasBasis hℓ hc hY hs

end UedaLevels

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

/-- The local fiber identifications from the second half of Lemma 3.1.
They carry the curve onto the nearby curve. The geometric input on the
moving boundary is persistence of the smooth, strictly negative Levi sign. -/
def FiberCharts : Prop :=
  ∀ z U, Candidate (ρ z) (strong z) U →
    ∃ T : ∀ y : Circle, OpenPartialHomeomorph (F z) (F y),
      (∀ x ∈ closure U, T z x = x) ∧
      (∀ x ∈ closure U, ContinuousAt (fun p : Circle × F z => ρ p.1 (T p.1 p.2)) (z, x)) ∧
      ∀ᶠ y in 𝓝 z, closure U ⊆ (T y).source ∧
        T y '' {x | ρ z x = 0} = {x | ρ y x = 0} ∧ strong y (T y '' U)

/-- Relative compactness, both connectedness assertions and inclusion of
the curve are preserved by the local identifications of lines 927–943. -/
theorem transport_of_fiberCharts [∀ z, T2Space (F z)] (ht : FiberCharts ρ strong) :
    Transport ρ strong := by
  intro z U hU
  obtain ⟨T, hid, hc, ht'⟩ := ht z U hU
  refine ⟨fun y => T y, hid, hc, ?_⟩
  filter_upwards [ht'] with y hy
  obtain ⟨hsrc, hY, hstrong⟩ := hy
  have ho := (T y).isOpen_image_of_subset_source hU.isOpen (subset_closure.trans hsrc)
  have hcont := (T y).continuousOn.mono hsrc
  have he := image_closure_of_isCompact hU.compact hcont
  have hfr : frontier (T y '' U) = T y '' frontier U := by
    rw [frontier, frontier, ho.interior_eq, hU.isOpen.interior_eq, ← he,
      image_sdiff_of_injOn ((T y).injOn.mono hsrc) subset_closure]
  refine ⟨⟨ho, hU.connected.image _ (hcont.mono subset_closure), ?_, ?_, ?_, hstrong⟩,
    he.symm.subset⟩
  · rw [← hY]
    exact image_mono hU.contains
  · rw [← he]
    exact hU.compact.image_of_continuousOn hcont
  · rw [hfr]
    exact hU.boundaryConnected.image _ (hcont.mono frontier_subset_closure)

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

/-- Lemma 3.1, including the membership of every root of unity in every
tube condition. The index j starts at zero for the first tube. -/
theorem lemma_3_1 [∀ z, T2Space (F z)] (hc : ∀ z, Continuous (ρ z))
    (ht : FiberCharts ρ strong)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → FiniteTypeData (ρ z) (strong z))
    (j : ℕ) : IsOpen (goodSet ρ strong j) ∧ Dense (goodSet ρ strong j) ∧
      ∀ z, RootParameter z → z ∈ goodSet ρ strong j := by
  have hr : ∀ z, RootParameter z → z ∈ goodSet ρ strong j := by
    intro z hz
    have hf := hFinite z (holonomy_zero z) (holonomy_multiplier z) hz (iterate_ne_id_germ z)
    exact (hUeda z hf).hasBasis (hc z) _ (tube_isOpen (hc z) j) (zeroSet_subset_tube _ _)
  exact ⟨isOpen_goodSet ρ strong (transport_of_fiberCharts ρ strong ht) j,
    dense_rootParameters.mono (fun z hz => hr z hz), hr⟩

/-- Theorem 1.2 with connectedness of the domains and their boundaries
derived from Ueda's finite type normal form in Lemma 3.1. -/
theorem dense_gamma_parameters_v7 [∀ z, T2Space (F z)] (hc : ∀ z, Continuous (ρ z))
    (hn : ∀ z x, 0 ≤ ρ z x) (hk : ∀ z, IsCompact {x | ρ z x ≤ 1})
    (ht : FiberCharts ρ strong)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → FiniteTypeData (ρ z) (strong z))
    (hInfinite : ∀ z, ¬ RootParameter z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ {x | ρ z x = 0} ⊆ V ∧
      ∀ U, Candidate (ρ z) (strong z) U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (ρ z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ClassGamma finiteType flat z ∧
      HasBasis (ρ z) (strong z) ∧ BoundedPSH (ρ z) (pshOn z)} := by
  exact dense_gamma_parameters ρ strong finiteType flat pshOn hc hn hk
    (transport_of_fiberCharts ρ strong ht) hFinite
    (fun z hz => (hUeda z hz).hasBasis (hc z)) hInfinite hFlat hKOiii hKO

end Theorem

end DivisorNeighborhoods.Gamma
