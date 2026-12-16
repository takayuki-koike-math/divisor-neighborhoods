module

public import DivisorNeighborhoods.Ideals
public import UedaTypeLinearization.Formal.JetSheaf
public import UedaTypeLinearization.Formal.JetStalks

/-!
# Restricting a single jet of a generator (v7, Lemma 4.1)

We use the holomorphic germs, center ideals and locally representable sections
of `Ueda.Formal`. No element of a formal completion is required. The input
describing the divisor is its stalkwise factorization with bounded positive
multiplicities. The other input is a generator in local frames at exactly
the order `mMax * (2 * μ + 1) - 1`.

The output has local holomorphic lifts that are nowhere zero after shrinking.
On overlaps the lifted coordinate equation holds modulo the required power
of the divisor ideal. This is a local statement before assembling a smooth
Hermitian metric or estimating its curvature.
-/

@[expose] public section
noncomputable section

open Set Filter TopologicalSpace Ueda
open scoped Topology Manifold ContDiff

namespace DivisorNeighborhoods.Jet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {Y : Set X} {U : Opens Y} {mMax μ n : ℕ}

/-- The analytic local ring used by the jet sheaf. -/
abbrev HolGerm (x : X) := HolomorphicAlong 𝓘(ℂ, E) ({x} : Set X)

/-- The component ideals and multiplicities may vary from stalk to stalk.
The reduced factorization is a geometric hypothesis on these data. -/
structure DivisorData (Y : Set X) (mMax : ℕ) where
  positive : 0 < mMax
  ideal : ∀ p : Y, Ideal (HolGerm (E := E) (p : X))
  indices : Y → Finset ℕ
  component : ∀ p : Y, ℕ → Ideal (HolGerm (E := E) (p : X))
  mult : Y → ℕ → ℕ
  bounds : ∀ p, ∀ i ∈ indices p, 1 ≤ mult p i ∧ mult p i ≤ mMax
  reduced : ∀ p : Y, centerStalkIdeal 𝓘(ℂ, E) Y (p : X) =
    ∏ i ∈ indices p, component p i
  weighted : ∀ p, ideal p = ∏ i ∈ indices p, component p i ^ mult p i

namespace DivisorData

variable (D : DivisorData (E := E) Y mMax)

section Powers

omit [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Equation (4.6), in the actual local ring of holomorphic germs. -/
theorem cofinal (p : Y) (q : ℕ) :
    centerStalkIdeal 𝓘(ℂ, E) Y (p : X) ^ (mMax * q) ≤ D.ideal p ^ q ∧
    D.ideal p ^ q ≤ centerStalkIdeal 𝓘(ℂ, E) Y (p : X) ^ q := by
  rw [D.reduced p, D.weighted p]
  exact Ideals.cofinal_powers _ _ _ mMax q (D.bounds p)

theorem toDivisor (μ : ℕ) (p : Y) :
    centerStalkIdeal 𝓘(ℂ, E) Y (p : X) ^ (Ideals.orderFor mMax μ + 1) ≤
      D.ideal p ^ (2 * μ + 1) := by
  rw [Ideals.orderFor_succ mMax μ D.positive]
  exact (D.cofinal p _).1

theorem toReduced (μ : ℕ) (p : Y) :
    D.ideal p ^ (2 * μ + 1) ≤ centerStalkIdeal 𝓘(ℂ, E) Y (p : X) :=
  (D.cofinal p _).2.trans (Ideal.pow_le_self (Nat.succ_ne_zero _))

end Powers

/-- Evaluate the finite-order section at a point and pass to the quotient
by the ideal of `(2μ+1)D`. -/
def restrictAt (μ : ℕ) (U : Opens Y) (p : U) :
    Formal.Section (E := E) Y (Ideals.orderFor mMax μ) U →+*
      HolGerm (E := E) (p.val : X) ⧸ D.ideal p.val ^ (2 * μ + 1) :=
  (Ideal.Quotient.factor (D.toDivisor μ p.val)).comp
    (Formal.evaluation Y (Ideals.orderFor mMax μ) U p)

/-- The prescribed reduction is preserved by the new coordinates. -/
theorem reduction (s : Formal.Section (E := E) Y (Ideals.orderFor mMax μ) U) (p : U) :
    Ideal.Quotient.factor (D.toReduced μ p.val) (D.restrictAt μ U p s) =
      Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero _)) (s.val p) := by
  change Ideal.Quotient.factor _ (Ideal.Quotient.factor (D.toDivisor μ p.val) (s.val p)) = _
  rw [Ideal.Quotient.factor_comp_apply]

/-- On a locally principal center this quotient map is also defined on the
categorical stalk of the jet sheaf of types, via the round84 stalk equivalence. -/
def fromStalk (μ : ℕ) (p : Y) (P : Conormal.PrincipalEquationAt (E := E) Y p) :
    (Formal.typeSheaf (E := E) Y (Ideals.orderFor mMax μ)).presheaf.stalk p →
      HolGerm (E := E) (p : X) ⧸ D.ideal p ^ (2 * μ + 1) :=
  fun x => Ideal.Quotient.factor (D.toDivisor μ p)
    (Formal.stalkEquiv Y (Ideals.orderFor mMax μ) p P x)

/-- Every target stalk class has a preimage. This does not require a
surjectivity assertion on sections over an entire open set. -/
theorem fromStalk_surjective (μ : ℕ) (p : Y)
    (P : Conormal.PrincipalEquationAt (E := E) Y p) :
    Function.Surjective (D.fromStalk μ p P) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨(Formal.stalkEquiv Y (Ideals.orderFor mMax μ) p P).symm
    (Ideal.Quotient.mk _ f), ?_⟩
  rw [fromStalk, Equiv.apply_symm_apply, Ideal.Quotient.factor_mk]

/-- The categorical construction and the local formula agree on each germ. -/
theorem fromStalk_germ (μ : ℕ) (p : Y) (P : Conormal.PrincipalEquationAt (E := E) Y p)
    (hp : p ∈ U) (s : Formal.Section (E := E) Y (Ideals.orderFor mMax μ) U) :
    D.fromStalk μ p P ((Formal.typeSheaf (E := E) Y (Ideals.orderFor mMax μ)).presheaf.germ
      U p hp s) = D.restrictAt μ U ⟨p, hp⟩ s := by
  rw [fromStalk, Formal.stalkEquiv_germ]
  rfl

end DivisorData

/-- A holomorphic representative of a unit on a single infinitesimal
neighborhood, shrunk to an ambient open set on which it never vanishes. -/
structure UnitLift (s : Formal.Section (E := E) Y n U) (p : U)
    extends Formal.NearRepresentative s p where
  nonzero : ∀ x ∈ domain, func x ≠ 0

/-- To see that a representative is nonzero at the center, evaluate the jet
in the residue field. The quotient map factors the holomorphic value map
because every positive power of the center ideal vanishes on the center. -/
theorem exists_unitLift (s : Formal.Section (E := E) Y n U) (hs : IsUnit s) (p : U) :
    Nonempty (UnitLift s p) := by
  obtain ⟨A⟩ := Formal.Section.exists_nearRepresentative s p
  let ev : Formal.PointRing (E := E) Y n p.val →+* ℂ :=
    Ideal.Quotient.lift _ (holomorphicValue 𝓘(ℂ, E) (p.val : X) (by simp))
      (fun f hf => (mem_holomorphicVanishingIdeal 𝓘(ℂ, E) f).mp
        (centerStalkIdeal_le_maximal 𝓘(ℂ, E) Y p.val p.val.property
          (Ideal.pow_le_self (Nat.succ_ne_zero n) hf)) p.val (by simp))
  have hu : IsUnit (ev (s.val p)) :=
    hs.map (ev.comp (Formal.evaluation Y n U p))
  have hval : A.func p.val ≠ 0 := by
    have h := congrArg ev (A.represents p.val ⟨p.val.property, A.point_mem⟩)
    exact (show A.func p.val = ev (s.val p) from h).symm ▸ hu.ne_zero
  have hc := A.holomorphic.continuousOn.continuousAt (A.isOpen.mem_nhds A.point_mem)
  obtain ⟨W, hWsub, hW, hWp⟩ := mem_nhds_iff.mp (hc.eventually_ne hval)
  exact ⟨{
    domain := A.domain ∩ W
    isOpen := A.isOpen.inter hW
    point_mem := ⟨A.point_mem, hWp⟩
    trace_subset := fun x hx => A.trace_subset x ⟨hx.1, hx.2.1⟩
    func := A.func
    holomorphic := A.holomorphic.mono inter_subset_left
    represents := fun x hx => A.represents x ⟨hx.1, hx.2.1⟩
    nonzero := fun _ hx => hWsub hx.2
  }⟩

namespace UnitLift

variable {s : Formal.Section (E := E) Y n U} {p : U} (A : UnitLift s p)

/-- The germ of the lifted coefficient at any point of the ambient chart. -/
def germ (x : X) (hx : x ∈ A.domain) : HolGerm (E := E) x :=
  Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic x hx

theorem germ_isUnit (x : X) (hx : x ∈ A.domain) : IsUnit (A.germ x hx) :=
  isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, E) x _ (A.nonzero x hx)

end UnitLift

/-- The same ambient holomorphic representative works after restriction
to the ideal of the divisor with multiplicities. -/
theorem restrict_lift (D : DivisorData (E := E) Y mMax)
    {s : Formal.Section (E := E) Y (Ideals.orderFor mMax μ) U}
    {p : U} (A : UnitLift s p) (x : Y) (hx : (x : X) ∈ A.domain) :
    Ideal.Quotient.mk (D.ideal x ^ (2 * μ + 1)) (A.germ x hx) =
      D.restrictAt μ U ⟨x, A.trace_subset x ⟨x.property, hx⟩⟩ s := by
  have h := congrArg (Ideal.Quotient.factor (D.toDivisor μ x))
    (A.represents x ⟨x.property, hx⟩)
  exact h

variable {ι : Type}

/-- The data used from a generating section on the fixed thickening.
`transition i j` changes coordinates from frame j to frame i. Only the
germs of these changes on overlaps are needed for the local assertions. -/
structure Generator (Y : Set X) (n : ℕ) (ι : Type) where
  chart : ι → Opens Y
  covers : ∀ p : Y, ∃ i, p ∈ chart i
  coeff : ∀ i, Formal.Section (E := E) Y n (chart i)
  unit : ∀ i, IsUnit (coeff i)
  transition : ∀ i j (p : Y), p ∈ chart i → p ∈ chart j → (HolGerm (E := E) (p : X))ˣ
  equation : ∀ i j (p : Y) (hi : p ∈ chart i) (hj : p ∈ chart j),
    (coeff i).val ⟨p, hi⟩ = Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Y (p : X) ^ (n + 1))
      (transition i j p hi hj).val * (coeff j).val ⟨p, hj⟩

namespace Generator

/-- One choice of frame and holomorphic unit lift around the given point. -/
structure ChartLift (G : Generator (E := E) Y n ι) (p : Y) where
  index : ι
  mem : p ∈ G.chart index
  lift : UnitLift (G.coeff index) ⟨p, mem⟩

/-- Compactness selects finitely many ambient opens with nowhere-zero
holomorphic lifts of the coordinates of the same finite-order generator. -/
theorem finite_lifts (G : Generator (E := E) Y n ι) (hY : IsCompact Y) :
    ∃ (L : ∀ p : Y, ChartLift G p) (s : Finset Y),
      Y ⊆ ⋃ p ∈ s, (L p).lift.domain := by
  classical
  have h (p : Y) : Nonempty (ChartLift G p) := by
    obtain ⟨i, hi⟩ := G.covers p
    obtain ⟨A⟩ := exists_unitLift (G.coeff i) (G.unit i) ⟨p, hi⟩
    exact ⟨⟨i, hi, A⟩⟩
  let L := fun p => Classical.choice (h p)
  refine ⟨L, hY.elim_finite_subcover (fun p => (L p).lift.domain)
    (fun p => (L p).lift.isOpen) ?_⟩
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x, hx⟩, (L ⟨x, hx⟩).lift.point_mem⟩

variable (G : Generator (E := E) Y (Ideals.orderFor mMax μ) ι)
  (D : DivisorData (E := E) Y mMax)

/-- The restricted coordinates satisfy the unit and overlap equations for
the ideal of `(2μ+1)D`. The theorem `DivisorData.reduction` keeps the
prescribed restriction to the reduced center. -/
theorem restricted_equations :
    (∀ i (p : G.chart i), IsUnit (D.restrictAt μ _ p (G.coeff i))) ∧
    ∀ i j (p : Y) (hi : p ∈ G.chart i) (hj : p ∈ G.chart j),
      D.restrictAt μ _ ⟨p, hi⟩ (G.coeff i) =
        Ideal.Quotient.mk (D.ideal p ^ (2 * μ + 1)) (G.transition i j p hi hj).val *
          D.restrictAt μ _ ⟨p, hj⟩ (G.coeff j) := by
  refine ⟨fun i p => (G.unit i).map (D.restrictAt μ _ p), ?_⟩
  intro i j p hi hj
  have h := congrArg (Ideal.Quotient.factor (D.toDivisor μ p)) (G.equation i j p hi hj)
  rw [map_mul, Ideal.Quotient.factor_mk] at h
  exact h

variable {G} {p r : Y}

/-- The transition germ between the two chosen frames at an overlap point. -/
def change (A : ChartLift G p) (B : ChartLift G r)
    (x : Y) (ha : (x : X) ∈ A.lift.domain) (hb : (x : X) ∈ B.lift.domain) :
    (HolGerm (E := E) (x : X))ˣ :=
  G.transition A.index B.index x (A.lift.trace_subset x ⟨x.property, ha⟩)
    (B.lift.trace_subset x ⟨x.property, hb⟩)

/-- The overlap discrepancy between two holomorphic lifts belongs to the
divisor ideal power, even at a singular point of the reduced support. -/
theorem discrepancy_mem (A : ChartLift G p) (B : ChartLift G r)
    (x : Y) (ha : (x : X) ∈ A.lift.domain) (hb : (x : X) ∈ B.lift.domain) :
    (change A B x ha hb).val * B.lift.germ x hb - A.lift.germ x ha ∈
      D.ideal x ^ (2 * μ + 1) := by
  apply Ideal.Quotient.eq.mp
  rw [map_mul, restrict_lift D B.lift x hb, restrict_lift D A.lift x ha]
  exact ((G.restricted_equations D).2 A.index B.index x _ _).symm

/-- In local equations, the transition after changing frames by the lifts
is `1 + w^(2μ+1) b`. This is a germ identity with a holomorphic coefficient.
The nonvanishing lift allows division before estimating derivatives. -/
theorem transition_factorization (A : ChartLift G p) (B : ChartLift G r)
    (x : Y) (ha : (x : X) ∈ A.lift.domain) (hb : (x : X) ∈ B.lift.domain)
    (w : HolGerm (E := E) (x : X)) (hw : D.ideal x = Ideal.span {w}) :
    ∃ b : HolGerm (E := E) (x : X),
      (change A B x ha hb).val * B.lift.germ x hb =
        A.lift.germ x ha * (1 + w ^ (2 * μ + 1) * b) := by
  have hd := discrepancy_mem D A B x ha hb
  rw [hw, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd
  obtain ⟨a, ha'⟩ := hd
  have hba : A.lift.germ x ha ∣ a := (A.lift.germ_isUnit x ha).dvd
  obtain ⟨b, hb'⟩ := hba
  refine ⟨b, ?_⟩
  rw [sub_eq_iff_eq_add.mp ha', hb']
  ring

end Generator

end DivisorNeighborhoods.Jet
