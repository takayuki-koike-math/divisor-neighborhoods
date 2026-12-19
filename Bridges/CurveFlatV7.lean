module

public import Bridges.CurveTypeV7

/-!
# The order of the local defining systems in Theorem 1.3 (2)

The comparison in v7, lines 319–324, uses the fixed flat structure and
the prescribed generator on the curve. In the given divisor frames write
a local equation as wᵢ/aᵢ with aᵢ a holomorphic unit. Matching these equations
under the flat transitions modulo I^(m+2) is equivalent to matching the
coefficients aᵢ in the comparison bundle modulo I^(m+1). The extra power
is the local equation of the reduced divisor itself.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open CategoryTheory Kahler Assembly DivisorNeighborhoods.Flat.CenterGenerator
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

namespace CurveEquations

/-- Cancelling the local equation of the reduced divisor changes the
power from m + 2 to m + 1. Clearing the two frame factors and the flat
transition only multiplies by units. -/
theorem cancel_equation {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R) (m : ℕ) (x y c t : R) (a b : Rˣ)
    (hy : y ≠ 0) (hi : I = Ideal.span {y}) (ht : IsUnit t)
    (hx : x = c * t * y) :
    t * (y * b.inv) - x * a.inv ∈ I ^ (m + 2) ↔
      Ideal.Quotient.mk (I ^ (m+1)) (a : R) =
        Ideal.Quotient.mk (I ^ (m+1)) c * Ideal.Quotient.mk (I ^ (m+1)) (b : R) := by
  rw [← map_mul,Ideal.Quotient.eq]
  have hunit : IsUnit (t * (a.inv : R) * b.inv) :=
    (ht.mul a⁻¹.isUnit).mul b⁻¹.isUnit
  have he : t * (y * b.inv) - x * a.inv =
      (t * (a.inv : R) * b.inv) * (y * (↑a - c * ↑b)) := by
    rw [hx,mul_sub,mul_sub]
    congr 1
    · symm
      calc
        _ = t * (y * b.inv) * (a.inv * (a : R)) := by ring
        _ = _ := by rw [a.inv_val,mul_one]
    · symm
      calc
        _ = c * t * y * a.inv * (b.inv * (b : R)) := by ring
        _ = _ := by rw [b.inv_val,mul_one]
  rw [he,hi,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton,
    hunit.dvd_mul_left,pow_succ' y (m+1),mul_dvd_mul_iff_left hy]

section Local

variable {X E J : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {Y : Set X} {W : J → Set X}
    {C : DivisorNeighborhoods.Flat.LineCocycle (E := E) W}

/-- One holomorphic unit on an ambient neighborhood in a chosen frame. -/
structure Factor (C : DivisorNeighborhoods.Flat.LineCocycle (E := E) W)
    (i : J) (p : chart Y C i) where
  V : Set X
  isOpen : IsOpen V
  mem : p.val.val ∈ V
  sub : V ⊆ W i
  a : X → ℂ
  hol : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ a V
  ne : ∀ x ∈ V, a x ≠ 0

variable {i : J} {p : chart Y C i} (a : Factor C i p)

def Factor.germ (q : Y) (hq : q.val ∈ a.V) : (Jet.HolGerm (E := E) q.val)ˣ :=
  (isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ,E) q.val
    (Main.scalarPointGerm a.V a.isOpen a.a a.hol q.val hq) (a.ne _ hq)).unit

/-- Each point of each comparison chart has its own representative.
No compactness or coherence across different orders is required here. -/
abbrev Family (Y : Set X) (C : DivisorNeighborhoods.Flat.LineCocycle (E := E) W) :=
  ∀ i (p : chart Y C i), Factor C i p

variable (S : Family Y C) (m : ℕ)

/-- The numerical values are prescribed on the curve itself. -/
def Normalized (τ : DivisorNeighborhoods.Flat.CenterGenerator Y C) : Prop :=
  ∀ i (p : chart Y C i) (q : Y), q.val ∈ (S i p).V → (S i p).a q.val = τ.a i q.val

def residue (i : J) (p : chart Y C i) (q : Y) (hq : q.val ∈ (S i p).V) :
    Formal.PointRing (E := E) Y m q :=
  Ideal.Quotient.mk _ ((S i p).germ q hq).val

/-- Equality of the comparison coefficients in O_X / I^(m+1). -/
def Matches : Prop :=
  ∀ i j (p : chart Y C i) (r : chart Y C j) (q : Y)
    (hi : q.val ∈ (S i p).V) (hj : q.val ∈ (S j r).V),
    residue S m i p q hi = Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ,E) Y q.val ^ (m+1))
      (transitionUnit Y C i j q ((S i p).sub hi) ((S j r).sub hj)).val * residue S m j r q hj

private theorem transition_diag (i : J) (q : Y) (hi : q ∈ chart Y C i) :
    (transitionUnit Y C i i q hi hi).val = 1 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(C.isOpen i).eventually_mem (show q.val ∈ W i from hi)] with z hz
  exact mul_left_cancel₀ (C.ne i i z ⟨hz,hz⟩)
    ((C.law i i i z ⟨⟨hz,hz⟩,hz⟩).trans (mul_one _).symm)

variable {S m}

theorem Matches.local_eq (e : Matches S m) (i : J) (p : chart Y C i)
    (q : Y) (hq : q.val ∈ (S i p).V) :
    let r : chart Y C i := ⟨q,(S i p).sub hq⟩
    residue S m i p q hq = residue S m i r q (S i r).mem := by
  intro r
  have he := e i i p r q hq (S i r).mem
  rw [transition_diag,map_one,one_mul] at he
  exact he

/-- The diagonal choice of germs defines a locally represented section
on each comparison chart by the same-chart overlap condition. -/
def coefficients (e : Matches S m) (i : J) : Formal.Section (E := E) Y m (chart Y C i) := by
  refine ⟨fun p => residue S m i p p.val (S i p).mem,?_⟩
  intro p
  let a := S i p
  let V := Conormal.centerOpen Y a.V a.isOpen
  have hv : V ≤ chart Y C i := fun _ h => a.sub h
  exact ⟨V,a.mem,homOfLE hv,⟨a.V,a.isOpen,fun q => q.property,a.a,a.hol⟩,
    funext fun q => e.local_eq i p q.val q.property⟩

variable {τ : DivisorNeighborhoods.Flat.CenterGenerator Y C}

def toExtension (hn : Normalized S τ) (e : Matches S m) : Extension τ m where
  coeff := coefficients e
  unit i := by
    rw [UnitJet.unit_iff]
    intro p
    exact (S i p).ne _ (S i p).mem
  reduces i := by
    apply Formal.zeroJet_eq_of_values
    intro p
    rw [τ.coeff_value]
    exact (Formal.pointValue_truncate Y (Nat.zero_le m) p.val ((coefficients e i).val p)).trans
      (hn i p p.val (S i p).mem)
  overlaps i j q hi hj := e i j ⟨q,hi⟩ ⟨q,hj⟩ q (S i _).mem (S j _).mem

/-- An actual lift admits holomorphic unit representatives around all
points. Conversely, the local congruences glue to a single lift. -/
theorem extension_iff (τ : DivisorNeighborhoods.Flat.CenterGenerator Y C) (m : ℕ) :
    Nonempty (Extension τ m) ↔ ∃ S : Family Y C, Normalized S τ ∧ Matches S m := by
  constructor
  · rintro ⟨T⟩
    let A := fun i p => (Jet.exists_unitLift (T.coeff i) (T.unit i) p).some
    let S : Family Y C := fun i p =>
      ⟨(A i p).domain ∩ W i,(A i p).isOpen.inter (C.isOpen i),
        ⟨(A i p).point_mem,p.property⟩,inter_subset_right,(A i p).func,
        (A i p).holomorphic.mono inter_subset_left,fun x hx => (A i p).nonzero x hx.1⟩
    have hr (i) (p : chart Y C i) (q : Y) (hq : q.val ∈ (S i p).V) :
        residue S m i p q hq = (T.coeff i).val ⟨q,(S i p).sub hq⟩ :=
      (A i p).represents q.val ⟨q.property,hq.1⟩
    refine ⟨S,?_,?_⟩
    · intro i p q hq
      let r : chart Y C i := ⟨q,(S i p).sub hq⟩
      have he := τ.coeff_value i r
      rw [← T.reduces i] at he
      refine Eq.trans ?_ he
      exact (congrArg (Formal.pointValue Y m q) (hr i p q hq)).trans
        (Formal.pointValue_truncate Y (Nat.zero_le m) q ((T.coeff i).val r)).symm
    · intro i j p r q hi hj
      rw [hr,hr]
      exact T.overlaps i j q _ _
  rintro ⟨S,hn,e⟩
  exact ⟨toExtension hn e⟩

end Local

section Orders

variable {X E J K : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {Y : Set X} {W : J → Set X}
    {V : K → Set X} {L : DivisorNeighborhoods.Flat.LineCocycle (E := E) V}
    {C : DivisorNeighborhoods.Flat.LineCocycle (E := E) W}
    (D : Equations Y L) (t : Ueda.Flat.Cocycle W)
    (f : J → K) (hf : ∀ i, W i ⊆ V (f i)) (S : Family Y C)

/-- The germ of the defining function wᵢ/aᵢ at a point of its domain. -/
def defining (i : J) (p : chart Y C i) (q : Y) (hi : q.val ∈ (S i p).V) :
    Jet.HolGerm (E := E) q.val :=
  D.germ (f i) q.val (hf i ((S i p).sub hi)) * ((S i p).germ q hi).inv

/-- In the convention of the fixed flat cocycle, a system of order n
has tᵢⱼ w'ⱼ − w'ᵢ in I^(n+1) at every center-overlap point. -/
def HasOrder (n : ℕ) : Prop :=
  ∀ i j (p : chart Y C i) (r : chart Y C j) (q : Y)
    (hi : q.val ∈ (S i p).V) (hj : q.val ∈ (S j r).V),
    holomorphicConstant 𝓘(ℂ,E) ({q.val} : Set X) (t.toComplex W i j q.val) *
      defining D f hf S j r q hj - defining D f hf S i p q hi ∈
        centerStalkIdeal 𝓘(ℂ,E) Y q.val ^ (n+1)

variable (hC : ∀ i j x, x ∈ W i ∩ W j → C.g i j x * t.toComplex W i j x = L.g (f i) (f j) x)
    (hD : ∀ i (q : Y) (hi : q.val ∈ V i),
      centerStalkIdeal 𝓘(ℂ,E) Y q.val = Ideal.span {D.germ i q.val hi})

/-- The actual defining function on the ambient patch. -/
def coordinate (i : J) (p : chart Y C i) (x : X) : ℂ :=
  D.w (f i) x / (S i p).a x

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
include hf in
theorem coordinate_hol (i : J) (p : chart Y C i) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (coordinate D f S i p) (S i p).V := by
  change ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun x => D.w (f i) x * ((S i p).a x)⁻¹) (S i p).V
  exact ((D.hol (f i)).mono ((S i p).sub.trans (hf i))).mul
    ((S i p).hol.inv₀ (S i p).ne)

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
include hf in
theorem coordinate_zero (i : J) (p : chart Y C i) (x : X) (hx : x ∈ (S i p).V) :
    coordinate D f S i p x = 0 ↔ x ∈ Y := by
  rw [coordinate,div_eq_zero_iff,or_iff_left ((S i p).ne _ hx)]
  exact (D.support _ _ (hf i ((S i p).sub hx))).symm

omit [T2Space X] [FiniteDimensional ℂ E] in
theorem coordinate_germ (i : J) (p : chart Y C i) (q : Y) (hi : q.val ∈ (S i p).V) :
    Main.scalarPointGerm _ (S i p).isOpen _ (coordinate_hol D f hf S i p) q.val hi =
      defining D f hf S i p q hi := by
  apply ((S i p).germ q hi).isUnit.mul_left_inj.mp
  unfold defining
  rw [mul_assoc,Units.inv_val,mul_one]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(S i p).isOpen.eventually_mem hi] with z hz
  exact div_mul_cancel₀ _ ((S i p).ne _ hz)

omit [T2Space X] [FiniteDimensional ℂ E] in
include hD in
theorem coordinate_ideal (i : J) (p : chart Y C i) (q : Y) (hi : q.val ∈ (S i p).V) :
    centerStalkIdeal 𝓘(ℂ,E) Y q.val = Ideal.span {defining D f hf S i p q hi} := by
  rw [hD _ _ (hf i ((S i p).sub hi)),defining]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨((S i p).germ q hi).val,by rw [mul_assoc,Units.inv_val,mul_one]⟩
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

omit [T2Space X] [FiniteDimensional ℂ E] in
include hD in
/-- The order in terms of actual holomorphic functions and a holomorphic
remainder near each point, with the constant multiplier on that component. -/
theorem discrepancy_iff (n : ℕ) : HasOrder D t f hf S n ↔
    ∀ i j (p : chart Y C i) (r : chart Y C j) (q : Y),
      q.val ∈ (S i p).V → q.val ∈ (S j r).V →
      ∃ g : X → ℂ, (∀ᶠ x in 𝓝 q.val, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) ∧
        ∀ᶠ x in 𝓝 q.val, t.toComplex W i j q.val * coordinate D f S j r x -
          coordinate D f S i p x = (coordinate D f S i p x)^(n+1) * g x := by
  unfold HasOrder
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun p =>
    forall_congr' fun r => forall_congr' fun q => forall_congr' fun hi =>
    forall_congr' fun hj => ?_
  rw [coordinate_ideal D f hf S hD i p q hi,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,← coordinate_germ D f hf S i p q hi,
    ← coordinate_germ D f hf S j r q hj]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨g,he,hg⟩ := b.property
    rw [← (show HolomorphicAlong.ofFun 𝓘(ℂ,E) g hg = b from Subtype.ext he)] at hb
    refine ⟨g,by rwa [nhdsSet_singleton] at hg,?_⟩
    rw [← nhdsSet_singleton]
    exact Germ.coe_eq.mp (congrArg Subtype.val hb)
  rintro ⟨g,hg,he⟩
  rw [← nhdsSet_singleton] at hg he
  exact ⟨HolomorphicAlong.ofFun 𝓘(ℂ,E) g hg,Subtype.ext (Germ.coe_eq.mpr he)⟩

omit [FiniteDimensional ℂ E] in
include hC in
theorem flat_germ (i j : J) (q : Y) (hi : q ∈ chart Y C i) (hj : q ∈ chart Y C j) :
    D.germ (f i) q.val (hf i hi) =
      (transitionUnit Y C i j q hi hj).val *
      holomorphicConstant 𝓘(ℂ,E) ({q.val} : Set X) (t.toComplex W i j q.val) *
      D.germ (f j) q.val (hf j hj) := by
  have ho := (C.isOpen i).inter (C.isOpen j)
  have hq : q.val ∈ W i ∩ W j := ⟨hi,hj⟩
  have ht := Ueda.locallyConstant_on_open_eventually_eq _ ho _
    (t.toComplex_locallyConstant W i j) q.val hq
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [ho.eventually_mem hq,ht] with z hz he
  change D.w (f i) z = C.g i j z * t.toComplex W i j q.val * D.w (f j) z
  rw [← he,hC _ _ z hz]
  exact D.equation _ _ z ⟨hf i hz.1,hf j hz.2⟩

include hC hD in
theorem order_iff (m : ℕ) : HasOrder D t f hf S (m+1) ↔ Matches S m := by
  unfold HasOrder Matches
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun p =>
    forall_congr' fun r => forall_congr' fun q => forall_congr' fun hi =>
    forall_congr' fun hj => ?_
  let u := mem_chart_source E q.val
  let e := (RingEquiv.ofBijective (ChartStalk.pull u)
    (ChartStalk.pull_bijective u)).symm.trans (Comparison.stalkEquiv _)
  let : IsDomain (Jet.HolGerm (E := E) q.val) := Function.Injective.isDomain e e.injective
  exact cancel_equation _ m _ _ _ _ ((S i p).germ q hi) ((S j r).germ q hj)
    (D.germ_ne (hf j ((S j r).sub hj)) q.property) (hD _ _ _)
    ((isUnit_iff_ne_zero.mpr (DivisorNeighborhoods.Flat.flat_ne t i j q.val)).map
      (holomorphicConstant 𝓘(ℂ,E) ({q.val} : Set X)))
    (flat_germ D t f hf hC i j q ((S i p).sub hi) ((S j r).sub hj))

end Orders

end CurveEquations

open CurveEquations

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

section Order
variable {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0))

/-- Local defining systems for the given normalization, using only the
values of the prescribed generator on Y and analytic overlap conditions. -/
def curveOrder (n : ℕ) : Prop :=
  letI := h.charted
  letI := h.complex ∞
  let F := WeilFrames.choose A hd
  let P := Line.divisorCommon h hd ho hc b
  let C := DivisorNeighborhoods.Flat.comparison (F.frames.bundle h) P Prod.snd
    (fun _ _ hi => hi.2)
  let Y := supportOf A D
  ∃ S : Family Y C,
    (∀ i (p : chart Y C i) (q : Y) (hq : q.val ∈ (S i p).V),
      (S i p).a q.val =
        Formal.pointValue Y 0 q ((Line.Frames.jet (hy := Line.supportAnalytic A D)
          (hc := P.covers) h τ₀ i).val ⟨q,(S i p).sub hq⟩)) ∧
    HasOrder (F.frames.equations h) P.transition Prod.snd (fun _ _ hi => hi.2) S n

/-- For the reduced divisor in v7, the comparison from lines 319–324,
at a single order. The representatives may be chosen anew for each m. -/
theorem curveOrder_iff_lift
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hY : IsCompact (supportOf A D)) (hτ : Line.Generates τ₀) (m : ℕ) :
    curveOrder h hd ho hc b τ₀ (m+1) ↔
      ∃ s : Line.H0 (Line.comparisonModule h hd ho hc b m),
        restrictComparison h hd ho hc b m s = τ₀ := by
  let := h.charted
  let := h.complex ∞
  let F := WeilFrames.choose A hd
  let P := Line.divisorCommon h hd ho hc b
  let C := DivisorNeighborhoods.Flat.comparison (F.frames.bundle h) P Prod.snd
    (fun _ _ hi => hi.2)
  let Y := supportOf A D
  obtain ⟨τ,hτ'⟩ := Line.center_exists (h := h) (hy := Line.supportAnalytic A D)
    (L := C) (hc := P.covers) τ₀ hτ
  refine Iff.trans ?_ (Line.lifts_iff (h := h) (hy := Line.supportAnalytic A D)
    (L := C) (hc := P.covers) hτ m τ hτ').symm
  rw [extension_iff]
  unfold curveOrder
  dsimp only
  refine exists_congr fun S => and_congr ?_ ?_
  · refine forall_congr' fun i => forall_congr' fun p => forall_congr' fun q =>
      forall_congr' fun hq => ?_
    rw [← hτ' i]
    exact iff_of_eq (congrArg ((S i p).a q.val = ·)
      (τ.coeff_value i ⟨q,(S i p).sub hq⟩))
  refine order_iff _ _ _ _ _ ?_ ?_ m
  · intro i j x _
    exact div_mul_cancel₀ _ (DivisorNeighborhoods.Flat.flat_ne P.transition i j x)
  intro i q hi
  have hne : D ≠ 0 := fun he => (show (supportOf A D).Nonempty from ⟨q.val,q.property⟩).ne_empty
    ((Weil.support_empty D).mpr he)
  obtain ⟨Q,hQ,hm⟩ := attained hY hne
  rw [hred Q hQ] at hm
  have ht := F.cofinal h hY q.val i hi 1
  simp only [hm,Int.toNat_one,one_mul,pow_one] at ht
  exact le_antisymm ht.1 ht.2

/-- Supremum of the positive orders of the normalized defining systems.
It is infinite when every order is attainable, as in v7. -/
def curveSystemType : ℕ∞ :=
  ⨆ m : ℕ, ⨆ (_ : curveOrder h hd ho hc b τ₀ (m+1)), ((m : ℕ∞) + 1)

theorem lt_curveSystemType_iff
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hY : IsCompact (supportOf A D)) (hτ : Line.Generates τ₀) (m : ℕ) :
    (m : ℕ∞) < curveSystemType h hd ho hc b τ₀ ↔
      ∃ s : Line.H0 (Line.comparisonModule h hd ho hc b m),
        restrictComparison h hd ho hc b m s = τ₀ := by
  simp only [curveSystemType,lt_iSup_iff]
  constructor
  · rintro ⟨n,hn,hlt⟩
    obtain ⟨s,hs⟩ := (curveOrder_iff_lift h hd ho hc b τ₀ hred hY hτ n).mp hn
    have hmn : m ≤ n := by
      rw [← Nat.cast_add_one,ENat.natCast_lt_natCast] at hlt
      omega
    refine ⟨Line.Frames.down (hy := Line.supportAnalytic A D)
      (hc := (Line.divisorCommon h hd ho hc b).covers) hmn s,?_⟩
    unfold restrictComparison
    rw [Line.Frames.down_comp]
    exact hs
  intro hs
  exact ⟨m,(curveOrder_iff_lift h hd ho hc b τ₀ hred hY hτ m).mpr hs,
    ENat.natCast_add_one_le_iff.mp le_rfl⟩

/-- The first failed lift equals the supremum of the orders of the
normalized defining systems, with the same convention at infinity. -/
theorem comparisonType_eq_curveSystemType
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hY : IsCompact (supportOf A D)) (hτ : Line.Generates τ₀) :
    comparisonType h hd ho hc b τ₀ = (curveSystemType h hd ho hc b τ₀ : ℝ≥0∞) :=
  (curveType_iff_lifts h hd ho hc b τ₀ hτ _).mpr
    (lt_curveSystemType_iff h hd ho hc b τ₀ hred hY hτ)

end Order

variable [ConnectedSpace X]

/-- With the chosen normalization, compute the type by local equations
before applying the two cited theorems of Ueda. -/
def SystemFormula (hY : IsCompact (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W) : Prop :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  let Y := supportOf A D
  let d := surfaceDistance h Y
  ∀ τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0), Line.Generates τ₀ →
  let ℓ := curveSystemType h hd ho hc b τ₀
  comparisonType h hd ho hc b τ₀ = (ℓ : ℝ≥0∞) ∧
  ((∀ k : ℕ, ℓ = ↑(k+1 : ℕ) → UedaUpper h hY.isClosed d (k+1)) →
   (∀ k : ℕ, ℓ = ↑(k+1 : ℕ) → UedaLower h hY.isClosed d (k+1)) →
   ∀ H₀ : Reference (F.frames.bundle h),
     (ℓ : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
       (H₀.radius F.cover (F.frames.equations h))))

/-- Theorem 1.3 (2) with the order specified by the local defining
systems. Only Ueda's existence and constancy theorems at a positive
finite order are needed after the geometric assumptions of v7. -/
theorem theorem_1_3_2_system_v7
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} (ho : ∀ i, IsOpen (U i))
    (hc : ∀ y : supportOf A D, ∃ i, y ∈ U i)
    (t : Ueda.Flat.Cocycle U) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    CurveFlatFrames h hs (F.frames.bundle h) U t →
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (Y ⊆ ⋃ i, W i) ∧
    ∃ hu : U = fun i => (Subtype.val : supportOf A D → X) ⁻¹' W i,
    ∃ e : Ueda.Flat.NeighborhoodCocycleExtension Y W (Eq.mp (congrArg Ueda.Flat.Cocycle hu) t) I,
    (∀ i, e.source i = i) ∧
    (∀ i, (Subtype.val : Y → X) ⁻¹' e.domain i = U i) ∧
    let ho' := e.isOpen
    let hc' := e.covers
    let b := e.transition
    Nonempty (Line.onFlat h (Line.supportAnalytic A D) ho' hc' b 0 ≅ Line.onDivisor h hd 0) ∧
    (∃ τ₀ : Line.H0 (Line.comparisonModule h hd ho' hc' b 0), Line.Generates τ₀) ∧
    Nonempty (Reference (F.frames.bundle h)) ∧
    SystemFormula h hd hY ho' hc' b := by
  let := h.charted
  intro F Y a
  obtain ⟨W,hW,hcW,hu,e,hsrc,hdom,he⟩ :=
    theorem_1_3_2_curve_v7 h hd hred hs hk hY hcY ho hc t a
  refine ⟨W,hW,hcW,hu,e,hsrc,hdom,he.1,he.2.1,he.2.2.1,?_⟩
  unfold SystemFormula
  intro _ _ _ z hz ℓ
  refine ⟨comparisonType_eq_curveSystemType h hd e.isOpen e.covers e.transition z hred hY hz,?_⟩
  intro upper lower
  exact he.2.2.2 ℓ upper lower z hz
    (lt_curveSystemType_iff h hd e.isOpen e.covers e.transition z hred hY hz)

end DivisorNeighborhoods.VersionSeven
