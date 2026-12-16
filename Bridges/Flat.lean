module

public import Bridges.Jet
public import UedaTypeLinearization.Background.FlatNeighborhoodExtensionDerived
public import UedaTypeLinearization.CoverConstruction.ScalarFunctionRealization
public import UedaTypeLinearization.Formal.ZeroJet
public import Oka.Family

/-!
# A comparison cocycle near the reduced support (v7, Section 1)

A holomorphic line cocycle and a unitary locally constant cocycle on the
center may be presented on different covers. We extend the latter to a
finite common ambient refinement, divide the transitions, and retain the
given comparison isomorphism on the center. Throughout, transitions
send coordinates in the second frame to coordinates in the first.
-/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace Ueda
open scoped Topology Manifold ContDiff

namespace DivisorNeighborhoods.Flat

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E X J K R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Local holomorphic transition functions of a line bundle.
Only their restrictions to the specified overlaps are significant. -/
structure LineCocycle (W : K → Set X) where
  isOpen : ∀ k, IsOpen (W k)
  g : K → K → X → ℂ
  hol : ∀ j k, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g j k) (W j ∩ W k)
  ne : ∀ j k x, x ∈ W j ∩ W k → g j k x ≠ 0
  law : ∀ i j k x, x ∈ W i ∩ W j ∩ W k → g i j x * g j k x = g i k x

/-- The actual complex-analytic regularity in a finite-dimensional vector
space chart follows from Oka's Cauchy theorem. -/
theorem LineCocycle.analytic [FiniteDimensional ℂ E] {W : K → Set E}
    (L : LineCocycle (E := E) W) (i j : K) :
    AnalyticOnNhd ℂ (L.g i j) (W i ∩ W j) := by
  have ho := (L.isOpen i).inter (L.isOpen j)
  apply Oka.Cauchy.analyticOnNhd_of_differentiableOn ho
  intro x hx
  exact ((L.hol i j).contMDiffAt (ho.mem_nhds hx)).contDiffAt.differentiableAt
    (by simp) |>.differentiableWithinAt

/-- The complex realization of a flat transition is holomorphic on the
entire overlap, even when different components carry different constants. -/
theorem flat_holomorphic [T2Space X] {V : R → Set X} (hV : ∀ r, IsOpen (V r))
    (t : Ueda.Flat.Cocycle V) (r s : R) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (t.toComplex V r s) (V r ∩ V s) := by
  intro x hx
  have he := Ueda.locallyConstant_on_open_eventually_eq (V r ∩ V s)
    ((hV r).inter (hV s)) (t.toComplex V r s) (t.toComplex_locallyConstant V r s) x hx
  exact (contMDiffAt_const.congr_of_eventuallyEq he).contMDiffWithinAt

theorem flat_ne {V : R → Set X} (t : Ueda.Flat.Cocycle V) (r s : R) (x : X) :
    t.toComplex V r s x ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [t.toComplex_unit V r s x]
  exact one_ne_zero

variable {Y : Set X} {U : J → Set X} {W : K → Set X}
  {t : Ueda.Flat.Cocycle (fun j => (Subtype.val : Y → X) ⁻¹' U j)}

/-- The fixed identification of the restricted divisor bundle and the given
flat bundle, in their respective local frames. The coefficients need only
be locally holomorphic along the reduced center. -/
structure Identification (Y : Set X) (U : J → Set X)
    (t : Ueda.Flat.Cocycle (fun j => (Subtype.val : Y → X) ⁻¹' U j))
    (L : LineCocycle (E := E) W) where
  a : J → K → X → ℂ
  hol : ∀ j k, LocallyHolomorphicOnSubset 𝓘(ℂ, E) (Y ∩ (U j ∩ W k)) (a j k)
  ne : ∀ j k x, x ∈ Y ∩ (U j ∩ W k) → a j k x ≠ 0
  compatible : ∀ j j' k k' (x : Y), (x : X) ∈ U j ∩ W k → (x : X) ∈ U j' ∩ W k' →
    a j k x * t.toComplex (fun i => (Subtype.val : Y → X) ⁻¹' U i) j j' x =
      L.g k k' x * a j' k' x

/-- Coordinates of a nowhere-zero holomorphic section on the center. -/
structure CenterGenerator (Y : Set X) (L : LineCocycle (E := E) W) where
  a : K → X → ℂ
  hol : ∀ k, LocallyHolomorphicOnSubset 𝓘(ℂ, E) (Y ∩ W k) (a k)
  ne : ∀ k x, x ∈ Y ∩ W k → a k x ≠ 0
  equation : ∀ i j (x : Y), (x : X) ∈ W i → (x : X) ∈ W j →
    a i x = L.g i j x * a j x

section Comparison

variable [T2Space X] (L : LineCocycle (E := E) W)
  (H : Ueda.Flat.NeighborhoodCocycleExtension Y U t R) (f : R → K)
  (hf : ∀ r, H.domain r ⊆ W (f r))

/-- Transitions of the comparison line bundle on the common refinement.
The inverse flat factor is taken on the ambient open overlaps. -/
def comparison : LineCocycle (E := E) H.domain where
  isOpen := H.isOpen
  g r s x := L.g (f r) (f s) x / H.transition.toComplex H.domain r s x
  hol r s := by
    simp only [div_eq_mul_inv]
    exact ((L.hol (f r) (f s)).mono (inter_subset_inter (hf r) (hf s))).mul
      ((flat_holomorphic H.isOpen H.transition r s).inv₀
        (fun x _ => flat_ne H.transition r s x))
  ne r s x hx := div_ne_zero (L.ne _ _ _ ⟨hf r hx.1, hf s hx.2⟩)
    (flat_ne H.transition r s x)
  law r s u x hx := by
    rw [div_mul_div_comm, L.law _ _ _ _ ⟨⟨hf r hx.1.1, hf s hx.1.2⟩, hf u hx.2⟩,
      H.transition.toComplex_law H.domain r s u x hx]

/-- The original identification gives a generator on the reduced center.
Its coefficients are literally the original ones on the common refinement. -/
def centerGenerator (a : Identification Y U t L) :
    CenterGenerator Y (comparison L H f hf) where
  a r := a.a (H.source r) (f r)
  hol r := by
    intro x hx
    obtain ⟨V, hV, hxV, g, hg, he⟩ := a.hol (H.source r) (f r) x
      ⟨hx.1, H.subordinate r hx.2, hf r hx.2⟩
    exact ⟨V, hV, hxV, g, hg, fun _ hy => he
      ⟨⟨hy.1.1, H.subordinate r hy.1.2, hf r hy.1.2⟩, hy.2⟩⟩
  ne r x hx := a.ne _ _ x ⟨hx.1, H.subordinate r hx.2, hf r hx.2⟩
  equation r s x hr hs := by
    change a.a _ _ x = (L.g _ _ x / H.transition.toComplex H.domain r s x) * _
    rw [div_mul_eq_mul_div, eq_div_iff (flat_ne H.transition r s x),
      H.agrees r s x hr hs]
    exact a.compatible _ _ _ _ x ⟨H.subordinate r hr, hf r hr⟩
      ⟨H.subordinate s hs, hf s hs⟩

/-- The extension step of v7, lines 288–301. Compactness alone suffices
for the simultaneous refinement of the two given covers. -/
theorem exists_comparison (hY : IsCompact Y)
    (hU : ∀ j, IsOpen (U j)) (hcU : Y ⊆ ⋃ j, U j) (hcW : Y ⊆ ⋃ k, W k)
    (a : Identification Y U t L) :
    ∃ (S : Type) (_ : Fintype S) (A : Ueda.Flat.NeighborhoodCocycleExtension Y U t S)
      (i : S → K) (hi : ∀ r, A.domain r ⊆ W (i r))
      (b : CenterGenerator Y (comparison L A i hi)),
      ∀ r, b.a r = a.a (A.source r) (i r) := by
  obtain ⟨S, hS, A, i, hi⟩ := Ueda.Flat.neighborhoodCocycleExtension_refining
    Y hY U hU hcU W L.isOpen hcW t
  exact ⟨S, hS, A, i, hi, centerGenerator L A i hi a, fun _ => rfl⟩

end Comparison

section ZeroOrder

variable [IsManifold 𝓘(ℂ, E) ∞ X] {B : Opens Y}

/-- The order-zero jet uses the first power of the same vanishing ideal. -/
def asZeroPoint (p : Y) :
    Conormal.PointRing (E := E) Y p →+* Formal.PointRing (E := E) Y 0 p :=
  Ideal.Quotient.factor (by simp)

/-- Transport an actual reduced section to the order-zero jet sheaf,
preserving its local representatives. -/
def asZeroSection (s : Conormal.ScalarSection (E := E) Y B) :
    Formal.Section (E := E) Y 0 B :=
  ⟨fun p => asZeroPoint p.val (s.val p), by
    intro p
    obtain ⟨V, hpV, i, A, hA⟩ := s.property p
    refine ⟨V, hpV, i, A, ?_⟩
    funext q
    exact congrArg (asZeroPoint q.val) (congrFun hA q)⟩

theorem asZeroSection_value (s : Conormal.ScalarSection (E := E) Y B) (p : B) :
    Formal.pointValue Y 0 p.val ((asZeroSection s).val p) =
      Conormal.scalarFunction Y B s p.val := by
  rw [Conormal.scalarFunction_at Y B s p]
  change Formal.pointValue Y 0 p.val (asZeroPoint p.val (s.val p)) = _
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (s.val p)
  rw [← hf]
  rfl

/-- A locally ambient-holomorphic function on the reduced set defines a
jet on the original relative open set. There is no global extension premise. -/
def zeroSection (a : X → ℂ)
    (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Y B) a) :
    Formal.Section (E := E) Y 0 B :=
  asZeroSection (Conormal.scalarSectionOfFunction Y B a ha)

theorem zeroSection_value (a : X → ℂ)
    (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Y B) a) (p : B) :
    Formal.pointValue Y 0 p.val ((zeroSection a ha).val p) = a p.val := by
  rw [zeroSection, asZeroSection_value]
  exact Conormal.scalarSectionOfFunction_spec Y B a ha ⟨p.val, p.property, rfl⟩

omit [IsManifold 𝓘(ℂ, E) ∞ X] in
/-- The reciprocal of a nonvanishing local holomorphic function is again
locally represented even on a singular reduced center. -/
theorem locally_inv {S : Set X} (a : X → ℂ)
    (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) S a) (hne : ∀ x ∈ S, a x ≠ 0) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, E) S (fun x => (a x)⁻¹) := by
  intro x hx
  obtain ⟨V, hV, hxV, g, hg, he⟩ := ha x hx
  have hgx : g x ≠ 0 := (he ⟨hx, hxV⟩).symm ▸ hne x hx
  obtain ⟨D, hDg, hD, hxD⟩ := mem_nhds_iff.mp
    ((hg.continuousOn.continuousAt (hV.mem_nhds hxV)).eventually_ne hgx)
  exact ⟨V ∩ D, hV.inter hD, ⟨hxV, hxD⟩, fun y => (g y)⁻¹,
    (hg.mono inter_subset_left).inv₀ (fun _ hy => hDg hy.2),
    fun _ hy => congrArg Inv.inv (he ⟨hy.1, hy.2.1⟩)⟩

theorem zeroSection_isUnit (a : X → ℂ)
    (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Y B) a)
    (hne : ∀ x ∈ ambientCenterRegion Y B, a x ≠ 0) :
    IsUnit (zeroSection a ha) := by
  have hi := locally_inv a ha hne
  refine isUnit_iff_exists_inv.mpr ⟨zeroSection _ hi, ?_⟩
  apply Formal.zeroJet_eq_of_values
  intro p
  change Formal.pointValue Y 0 p.val
    ((zeroSection a ha).val p * (zeroSection _ hi).val p) = Formal.pointValue Y 0 p.val 1
  rw [map_mul, map_one, zeroSection_value, zeroSection_value]
  exact mul_inv_cancel₀ (hne p.val ⟨p.val, p.property, rfl⟩)

end ZeroOrder

section Generator

open CategoryTheory

variable [IsManifold 𝓘(ℂ, E) ∞ X] {L : LineCocycle (E := E) W}

namespace CenterGenerator

/-- Relative opens of the given comparison atlas. -/
abbrev chart (Y : Set X) (L : LineCocycle (E := E) W) (i : K) : Opens Y :=
  Conormal.centerOpen Y (W i) (L.isOpen i)

variable (A : CenterGenerator Y L)

omit [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem chart_hol (i : K) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Y (chart Y L i)) (A.a i) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, hV, hxV, f, hf, he⟩ := A.hol i x ⟨x.property, hx⟩
  refine ⟨V, hV, hxV, f, hf, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hyV⟩
  exact he ⟨⟨y.property, hy⟩, hyV⟩

def coeff (i : K) : Formal.Section (E := E) Y 0 (chart Y L i) :=
  zeroSection (A.a i) (A.chart_hol i)

theorem coeff_isUnit (i : K) : IsUnit (A.coeff i) := by
  apply zeroSection_isUnit
  rintro _ ⟨p, hp, rfl⟩
  exact A.ne i p ⟨p.property, hp⟩

theorem coeff_value (i : K) (p : chart Y L i) :
    Formal.pointValue Y 0 p.val ((A.coeff i).val p) = A.a i p.val :=
  zeroSection_value _ _ p

/-- Overlap functions give actual jet sections before any evaluation. -/
def transitionSection (Y : Set X) (L : LineCocycle (E := E) W) (i j : K) :
    Formal.Section (E := E) Y 0 (chart Y L i ⊓ chart Y L j) :=
  Formal.representativeSection {
    domain := W i ∩ W j
    isOpen := (L.isOpen i).inter (L.isOpen j)
    contains := fun x => x.property
    func := L.g i j
    holomorphic := L.hol i j
  } 0

/-- Equality on the entire reduced overlap gives equality of jet sections.
Evaluating at just one numerical point would not establish this. -/
theorem overlap (i j : K) :
    Formal.restriction Y 0 (homOfLE (inf_le_left :
      chart Y L i ⊓ chart Y L j ≤ chart Y L i)) (A.coeff i) =
    transitionSection Y L i j * Formal.restriction Y 0 (homOfLE (inf_le_right :
      chart Y L i ⊓ chart Y L j ≤ chart Y L j)) (A.coeff j) := by
  apply Formal.zeroJet_eq_of_values
  intro x
  let xi : chart Y L i := ⟨x.val, x.property.1⟩
  let xj : chart Y L j := ⟨x.val, x.property.2⟩
  change Formal.pointValue Y 0 xi.val ((A.coeff i).val xi) =
    Formal.pointValue Y 0 x.val ((transitionSection Y L i j).val x * (A.coeff j).val xj)
  rw [A.coeff_value, map_mul]
  change A.a i x.val = L.g i j x.val * Formal.pointValue Y 0 xj.val ((A.coeff j).val xj)
  rw [A.coeff_value]
  exact A.equation i j x.val x.property.1 x.property.2

/-- A transition is a unit in the ambient ring of holomorphic germs. -/
def transitionUnit (Y : Set X) (L : LineCocycle (E := E) W) (i j : K)
    (p : Y) (hi : p ∈ chart Y L i) (hj : p ∈ chart Y L j) :
    (Jet.HolGerm (E := E) (p : X))ˣ :=
  (isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, E) (p : X)
    (Main.scalarPointGerm (W i ∩ W j) ((L.isOpen i).inter (L.isOpen j))
      (L.g i j) (L.hol i j) p ⟨hi, hj⟩)
    (L.ne i j p ⟨hi, hj⟩)).unit

/-- The reduced generator `τ₀` from lines 309–315 of v7, expressed in the
same type as the finite-order generators used in `Bridges.Jet`. -/
def toJet (hc : Y ⊆ ⋃ i, W i) : Jet.Generator (E := E) Y 0 K where
  chart := chart Y L
  covers p := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc p.property)
    exact ⟨i, hi⟩
  coeff := A.coeff
  unit := A.coeff_isUnit
  transition := transitionUnit Y L
  equation i j p hi hj := by
    let x : ↥(chart Y L i ⊓ chart Y L j) := ⟨p, hi, hj⟩
    exact congrArg (fun s => s.val x) (A.overlap i j)

/-- If a coordinate at the order chosen in Lemma 4.1 extends the prescribed
zero jet, its restriction modulo the weighted ideal power has exactly the
same reduction. Only that one finite-order extension is an input. -/
theorem restriction_preserves_generator {m μ : ℕ} (D : Jet.DivisorData (E := E) Y m)
    (hc : Y ⊆ ⋃ i, W i) (i : K)
    (s : Formal.Section (E := E) Y (Ideals.orderFor m μ) (chart Y L i))
    (hext : Formal.truncate Y (Nat.zero_le _) (chart Y L i) s = A.coeff i)
    (p : chart Y L i) :
    Ideal.Quotient.factor (D.toReduced μ p.val) (D.restrictAt μ _ p s) =
      Formal.pointReduction Y 0 p.val (((A.toJet hc).coeff i).val p) := by
  rw [D.reduction]
  change _ = Formal.pointReduction Y 0 p.val ((A.coeff i).val p)
  rw [← hext]
  change _ = Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero 0))
    (Formal.pointTruncate Y (Nat.zero_le _) p.val (s.val p))
  rw [Formal.pointTruncate, Ideal.Quotient.factor_comp_apply]

end CenterGenerator

/-- The comparison construction with the specified identification retained
as an order-zero generator. The new cover is finite and the jet evaluates
to the given comparison coefficients at every point of every chart. -/
theorem exists_comparison_jet [T2Space X] (hY : IsCompact Y)
    (hU : ∀ j, IsOpen (U j)) (hcU : Y ⊆ ⋃ j, U j) (hcW : Y ⊆ ⋃ k, W k)
    (a : Identification Y U t L) :
    ∃ (S : Type) (_ : Fintype S) (H : Ueda.Flat.NeighborhoodCocycleExtension Y U t S)
      (i : S → K) (hi : ∀ r, H.domain r ⊆ W (i r))
      (A : CenterGenerator Y (comparison L H i hi)),
      ∀ r (p : (A.toJet H.covers).chart r),
        Formal.pointValue Y 0 p.val (((A.toJet H.covers).coeff r).val p) =
          a.a (H.source r) (i r) p.val := by
  obtain ⟨S, hS, H, i, hi, A, hA⟩ := exists_comparison L hY hU hcU hcW a
  refine ⟨S, hS, H, i, hi, A, ?_⟩
  intro r p
  exact (A.coeff_value r p).trans (congrFun (hA r) p.val)

end Generator

end DivisorNeighborhoods.Flat
