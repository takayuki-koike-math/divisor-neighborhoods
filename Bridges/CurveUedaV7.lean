module

public import Bridges.CurveFlatV7

/-!
# Removing the choice of generator from the order of a defining system

In the comparison of v7, lines 319–324, the flat transitions are fixed.
A system of positive order already induces a nowhere vanishing section of
the comparison bundle along the curve. Its ratio to the prescribed section
is a single nonzero constant on the compact connected curve. Rescaling by
this constant preserves the order. Thus the two results quoted from Ueda
can use the order of the defining systems without any prescribed generator.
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

private theorem ratio_constant {X : Type} [TopologicalSpace X] {Y : Set X}
    {A : ComplexGeometry.Atlas X} (hs : IsSubmanifold A Y)
    (hY : IsCompact Y) (hcY : IsConnected Y) (f : Y → ℂ)
    (hgood : ∀ q, hs.atlas.Good f q) : ∃ c, ∀ q, f q = c := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hcY
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun q => (hgood q).continuousAt
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.norm.continuousOn
  let T := {q | f q = f p}
  have ho : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro q hq
    change f q = f p at hq
    let e := (hs.atlas.chart q).e
    have hx : q ∈ e.source := hs.atlas.mem q
    have ha : AnalyticAt ℂ (f ∘ e.symm) (e q) := hgood q
    have hd := ha.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt)
    have hm : IsLocalMax (norm ∘ (f ∘ e.symm)) (e q) := by
      filter_upwards with z
      change ‖f (e.symm z)‖ ≤ ‖f (e.symm (e q))‖
      rw [e.left_inv hx,hq]
      exact hp (mem_univ _)
    have he := Complex.eventually_eq_of_isLocalMax_norm hd hm
    filter_upwards [(e.continuousAt hx).eventually he,
      e.open_source.eventually_mem hx] with r hr hr'
    change f r = f p
    simpa only [Function.comp_apply,e.left_inv hr',e.left_inv hx,hq] using hr
  have ht : IsClopen T := ⟨isClosed_eq hf continuous_const,ho⟩
  exact ⟨f p,fun q => show q ∈ T from (ht.eq_univ ⟨p,rfl⟩).symm ▸ mem_univ q⟩

section Local

variable {X E J : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {Y : Set X} {W : J → Set X}
    {C : DivisorNeighborhoods.Flat.LineCocycle (E := E) W}
    {S : Family Y C} {m : ℕ}

/-- The comparison equation on the reduced curve follows by evaluation. -/
theorem Matches.value (e : Matches S m) (i j : J) (p : chart Y C i) (r : chart Y C j)
    (q : Y) (hi : q.val ∈ (S i p).V) (hj : q.val ∈ (S j r).V) :
    (S i p).a q.val = C.g i j q.val * (S j r).a q.val := by
  have he := congrArg (Formal.pointValue Y m q) (e i j p r q hi hj)
  rw [map_mul] at he
  exact he

def Factor.scale {i : J} {p : chart Y C i} (a : Factor C i p) (c : ℂ) (hc : c ≠ 0) :
    Factor C i p where
  V := a.V
  isOpen := a.isOpen
  mem := a.mem
  sub := a.sub
  a x := c * a.a x
  hol := contMDiffOn_const.mul a.hol
  ne x hx := mul_ne_zero hc (a.ne x hx)

theorem Matches.scale (e : Matches S m) (c : ℂ) (hc : c ≠ 0) :
    Matches (fun i p => (S i p).scale c hc) m := by
  have he (i) (p : chart Y C i) (q : Y) (hq : q.val ∈ (S i p).V) :
      residue (fun i p => (S i p).scale c hc) m i p q hq =
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ,E) Y q.val ^ (m+1))
        (holomorphicConstant 𝓘(ℂ,E) ({q.val} : Set X) c) * residue S m i p q hq := by
    unfold residue
    rw [← map_mul]
    rfl
  intro i j p r q hi hj
  rw [he i p q hi,he j r q hj,e i j p r q hi hj]
  exact mul_left_comm _ _ _

end Local

/-- Normalize a matching family against the chosen generator by a single
constant. Holomorphicity of the quotient uses ANNS III.2.8(ii) on the
submanifold and the ambient Oka analytic pullback. -/
theorem Matches.normalize {X J : Type} [TopologicalSpace X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2) {Y : Set X}
    (hs : IsSubmanifold A Y) (hY : IsCompact Y) (hcY : IsConnected Y)
    {W : J → Set X} (cover : Y ⊆ ⋃ i, W i) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {C : DivisorNeighborhoods.Flat.LineCocycle (E := H 2) W}
      (τ : DivisorNeighborhoods.Flat.CenterGenerator Y C)
      {S : Family Y C} {m : ℕ}, Matches S m →
      ∃ S' : Family Y C, Normalized S' τ ∧ Matches S' m := by
  let := h.charted
  let := h.complex ∞
  intro C τ S m e
  choose d hd using (fun q : Y => mem_iUnion.mp (cover q.property))
  let R := fun q : Y => S (d q) ⟨q,hd q⟩
  let f := fun q : Y => (R q).a q.val / τ.a (d q) q.val
  have he (i : J) (p : chart Y C i) (q : Y) (hi : q.val ∈ (S i p).V) :
      f q = (S i p).a q.val / τ.a i q.val := by
    unfold f R
    rw [e.value _ _ _ p q (R q).mem hi,τ.equation _ _ q (hd q) ((S i p).sub hi)]
    exact mul_div_mul_left _ _ (C.ne _ _ _ ⟨hd q,(S i p).sub hi⟩)
  have hgood (q : Y) : hs.atlas.Good f q := by
    obtain ⟨V,ho,hq,g,hg,heq⟩ := τ.hol (d q) q.val ⟨q.property,hd q⟩
    have hn : g q.val ≠ 0 := (heq ⟨⟨q.property,hd q⟩,hq⟩).trans_ne
      (τ.ne _ _ ⟨q.property,hd q⟩)
    refine hs.extension_iff.mpr ⟨fun x => (R q).a x / g x,?_,?_⟩
    · apply (Atlas.good_iff (h.admitted q.val) (h.mem q.val)).mpr
      exact Coordinates.analytic_pull
        (((R q).hol.contMDiffAt ((R q).isOpen.mem_nhds (R q).mem)).div₀
          (hg.contMDiffAt (ho.mem_nhds hq)) hn)
    have ht := continuous_subtypeVal.tendsto q
    filter_upwards [ht.eventually ((R q).isOpen.eventually_mem (R q).mem),
      ht.eventually (ho.eventually_mem hq)] with y hy hy'
    change (R q).a y.val / g y.val = f y
    rw [heq ⟨⟨y.property,(R q).sub hy⟩,hy'⟩]
    exact (he (d q) ⟨q,hd q⟩ y hy).symm
  obtain ⟨c,hc⟩ := ratio_constant hs hY hcY f hgood
  obtain ⟨x,hx⟩ := hcY.nonempty
  let q : Y := ⟨x,hx⟩
  have hn : c ≠ 0 := by
    rw [← hc q]
    exact div_ne_zero ((R q).ne _ (R q).mem) (τ.ne _ _ ⟨q.property,hd q⟩)
  refine ⟨_,?_,e.scale c⁻¹ (inv_ne_zero hn)⟩
  intro i p y hy
  have ha := (div_eq_iff (τ.ne i y.val ⟨y.property,(S i p).sub hy⟩)).mp
    ((he i p y hy).symm.trans (hc y))
  change c⁻¹ * (S i p).a y.val = _
  rw [ha,inv_mul_cancel_left₀ hn]

section Equations

variable {X E J K : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {Y : Set X} {W : J → Set X}
    {V : K → Set X} {L : DivisorNeighborhoods.Flat.LineCocycle (E := E) V}
    (D : Equations Y L) (t : Ueda.Flat.Cocycle W)
    (f : J → K) (C : DivisorNeighborhoods.Flat.LineCocycle (E := E) W)

/-- Choose a single local equation around each point of Y, in any
available frame. No agreement of the choices of frames is required. -/
def PointOrder (n : ℕ) : Prop :=
  ∃ d : Y → J, ∃ hd : ∀ p : Y, p.val ∈ W (d p),
  ∃ R : ∀ p : Y, Factor C (d p) ⟨p,hd p⟩,
    let u := fun (p : Y) (x : X) => D.w (f (d p)) x / (R p).a x
    ∀ p r q : Y, q.val ∈ (R p).V → q.val ∈ (R r).V →
      ∃ g : X → ℂ, (∀ᶠ x in 𝓝 q.val, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) ∧
        ∀ᶠ x in 𝓝 q.val, t.toComplex W (d p) (d r) q.val * u r x -
          u p x = (u p x)^(n+1) * g x

/-- Transport a defining equation from the selected frame to each other
frame at its center. The multiplier is locally constant at the overlap
point, so the holomorphic remainder changes only by a constant factor. -/
theorem pointOrder_iff (cover : Y ⊆ ⋃ i, W i) (hf : ∀ i, W i ⊆ V (f i))
    (hC : ∀ i j x, x ∈ W i ∩ W j → C.g i j x * t.toComplex W i j x = L.g (f i) (f j) x)
    (hD : ∀ i (q : Y) (hi : q.val ∈ V i),
      centerStalkIdeal 𝓘(ℂ,E) Y q.val = Ideal.span {D.germ i q.val hi}) (n : ℕ) :
    PointOrder D t f C n ↔ ∃ S : Family Y C, HasOrder D t f hf S n := by
  constructor
  · rintro ⟨d,hd,R,he⟩
    let u := fun (p : Y) (x : X) => D.w (f (d p)) x / (R p).a x
    let S : Family Y C := fun i p =>
      { V := W i ∩ (R p.val).V
        isOpen := (C.isOpen i).inter (R p.val).isOpen
        mem := ⟨p.property,(R p.val).mem⟩
        sub := inter_subset_left
        a := fun x => C.g i (d p.val) x * (R p.val).a x
        hol := ((C.hol i (d p.val)).mono
          (inter_subset_inter_right _ (R p.val).sub)).mul
          ((R p.val).hol.mono inter_subset_right)
        ne := fun x hx => mul_ne_zero (C.ne _ _ _ ⟨hx.1,(R p.val).sub hx.2⟩)
          ((R p.val).ne x hx.2) }
    have ht (i : J) (p : chart Y C i) (q : Y) (hi : q.val ∈ (S i p).V) :
        ∀ᶠ x in 𝓝 q.val, coordinate D f S i p x =
          t.toComplex W i (d p.val) q.val * u p.val x := by
      have ho := (C.isOpen i).inter (C.isOpen (d p.val))
      have hq : q.val ∈ W i ∩ W (d p.val) := ⟨hi.1,(R p.val).sub hi.2⟩
      have hl := Ueda.locallyConstant_on_open_eventually_eq _ ho _
        (t.toComplex_locallyConstant W i (d p.val)) q.val hq
      filter_upwards [ho.eventually_mem hq,hl] with x hx htx
      change D.w (f i) x / (C.g i (d p.val) x * (R p.val).a x) =
        _ * (D.w (f (d p.val)) x / _)
      rw [D.equation _ _ x ⟨hf i hx.1,hf _ hx.2⟩,← hC i (d p.val) x hx,
        mul_assoc,htx,mul_div_mul_left _ _ (C.ne _ _ _ hx),mul_div_assoc]
    refine ⟨S,(discrepancy_iff D t f hf S hD n).mpr ?_⟩
    intro i j p r q hi hj
    obtain ⟨g,hg,hg'⟩ := he p.val r.val q hi.2 hj.2
    let c := t.toComplex W i (d p.val) q.val
    have hn : c ≠ 0 := DivisorNeighborhoods.Flat.flat_ne t _ _ _
    have law : t.toComplex W i j q.val * t.toComplex W j (d r.val) q.val =
        c * t.toComplex W (d p.val) (d r.val) q.val := by
      rw [t.toComplex_law W _ _ _ _ ⟨⟨hi.1,hj.1⟩,(R r.val).sub hj.2⟩]
      exact (t.toComplex_law W _ _ _ _ ⟨⟨hi.1,(R p.val).sub hi.2⟩,(R r.val).sub hj.2⟩).symm
    refine ⟨fun x => (c / c^(n+1)) * g x,hg.mono fun _ hx => contMDiffAt_const.mul hx,?_⟩
    filter_upwards [ht i p q hi,ht j r q hj,hg'] with x hx hy hz
    rw [hx,hy,← mul_assoc,law,mul_assoc,← mul_sub,hz,mul_pow]
    rw [mul_mul_mul_comm _ _ (c / c^(n+1)),mul_comm _ (c / c^(n+1)),
      div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  rintro ⟨S,hS⟩
  choose d hd using (fun q : Y => mem_iUnion.mp (cover q.property))
  refine ⟨d,hd,fun p => S (d p) ⟨p,hd p⟩,?_⟩
  intro _ p r q hi hj
  exact (discrepancy_iff D t f hf S hD n).mp hS _ _ ⟨p,hd p⟩ ⟨r,hd r⟩ q hi hj

end Equations

end CurveEquations

open CurveEquations

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

section Order

variable {I : Type} {W : I → Set X}
    (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)

/-- Order n for the fixed flat multipliers in v7. The local defining
functions uᵢ are the divisor equations divided by holomorphic units.
The discrepancy is uᵢ^(n+1) times a holomorphic function near each
point of an overlap. No values are prescribed for the units on Y. -/
def uedaOrder (n : ℕ) : Prop :=
  letI := h.charted
  letI := h.complex ∞
  let F := WeilFrames.choose A hd
  let P := Line.divisorCommon h hd ho hc b
  let C := DivisorNeighborhoods.Flat.comparison (F.frames.bundle h) P Prod.snd
    (fun _ _ hi => hi.2)
  PointOrder (F.frames.equations h) P.transition Prod.snd C n

/-- Supremum of the positive orders attainable for the given flat
multipliers. This definition has no section on Y as an input. -/
def uedaSystemType : ℕ∞ :=
  ⨆ m : ℕ, ⨆ (_ : uedaOrder h hd ho hc b (m+1)), ((m : ℕ∞) + 1)

variable (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0))
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    (hτ : Line.Generates τ₀)

include hred hs hY hcY hτ

/-- For each m the unnormalized analytic condition at order m+1
is exactly the lifting condition for the chosen generator on Yₘ. -/
theorem uedaOrder_iff_lift (m : ℕ) :
    uedaOrder h hd ho hc b (m+1) ↔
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
  have hD (i) (q : Y) (hi : q.val ∈ F.frames.W i) :
      centerStalkIdeal 𝓘(ℂ,H 2) Y q.val = Ideal.span {(F.frames.equations h).germ i q.val hi} := by
    have hne : D ≠ 0 := fun he => hcY.nonempty.ne_empty ((Weil.support_empty D).mpr he)
    obtain ⟨Q,hQ,hm⟩ := attained hY hne
    rw [hred Q hQ] at hm
    have ht := F.cofinal h hY q.val i hi 1
    simp only [hm,Int.toNat_one,one_mul,pow_one] at ht
    exact le_antisymm ht.1 ht.2
  have hC (i j) (x : X) (_ : x ∈ P.domain i ∩ P.domain j) :
      C.g i j x * P.transition.toComplex P.domain i j x = (F.frames.bundle h).g i.2 j.2 x :=
    div_mul_cancel₀ _ (DivisorNeighborhoods.Flat.flat_ne P.transition i j x)
  refine Iff.trans (pointOrder_iff (F.frames.equations h) P.transition Prod.snd C P.covers
    (fun _ _ hi => hi.2) hC hD (m+1)) ?_
  have he (S : Family Y C) := order_iff (F.frames.equations h) P.transition Prod.snd
    (fun _ _ hi => hi.2) S hC hD m
  constructor
  · rintro ⟨S,hS⟩
    exact Matches.normalize h hs hY hcY P.covers τ ((he S).mp hS)
  rintro ⟨S,_,hS⟩
  exact ⟨S,(he S).mpr hS⟩

/-- The type used by the two Ueda inputs agrees with the first failure of
the lifting problem of v7, including when all finite lifts exist. -/
theorem comparisonType_eq_uedaSystemType :
    comparisonType h hd ho hc b τ₀ = (uedaSystemType h hd ho hc b : ℝ≥0∞) := by
  rw [comparisonType_eq_curveSystemType h hd ho hc b τ₀ hred hY hτ]
  simp only [curveSystemType,uedaSystemType,
    curveOrder_iff_lift h hd ho hc b τ₀ hred hY hτ,
    uedaOrder_iff_lift h hd ho hc b τ₀ hred hs hY hcY hτ]

/-- In finite type k+1 the system exists at order k+1 and fails
at the very next order. These are the two overlap conditions needed
to invoke the finite-type results of Ueda. -/
theorem comparisonType_iff_uedaOrder (k : ℕ) :
    comparisonType h hd ho hc b τ₀ = ((k+1 : ℕ) : ℝ≥0∞) ↔
      uedaOrder h hd ho hc b (k+1) ∧ ¬ uedaOrder h hd ho hc b (k+2) := by
  have hok (m : ℕ) : uedaOrder h hd ho hc b (m+1) ↔ ¬ liftFails h hd ho hc b τ₀ m := by
    rw [uedaOrder_iff_lift h hd ho hc b τ₀ hred hs hY hcY hτ,liftFails,not_not]
    exact Line.generating_lift (hy := Line.supportAnalytic A D)
      (hF := (Line.divisorCommon h hd ho hc b).covers) h hτ m
  rw [comparisonType_succ_iff,hok k,hok (k+1),not_not]

end Order

variable [ConnectedSpace X]

/-- The two finite-type inputs now refer only to analytic orders for the
fixed flat structure. The same type computes the first failed lift for
every generator on the curve and the infimum for every reference norm. -/
def UedaFormula (hY : IsCompact (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W) : Prop :=
  letI := h.charted
  let F := WeilFrames.choose A hd
  let Y := supportOf A D
  let d := surfaceDistance h Y
  let order := uedaOrder h hd ho hc b
  let ℓ := uedaSystemType h hd ho hc b
  (∀ τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0), Line.Generates τ₀ →
    comparisonType h hd ho hc b τ₀ = (ℓ : ℝ≥0∞)) ∧
  ((∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaUpper h hY.isClosed d (k+1)) →
   (∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaLower h hY.isClosed d (k+1)) →
   ∀ H₀ : Reference (F.frames.bundle h),
     (ℓ : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
       (H₀.radius F.cover (F.frames.equations h))))

/-- Theorem 1.3 (2) in terms of local defining systems. Neither of the
two cited results requires a choice of generator or a formal lifting
criterion as an additional input. -/
theorem theorem_1_3_2_ueda_v7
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
    UedaFormula h hd hY ho' hc' b := by
  let := h.charted
  intro F Y a
  obtain ⟨W,hW,hcW,hu,e,hsrc,hdom,he⟩ :=
    theorem_1_3_2_curve_v7 h hd hred hs hk hY hcY ho hc t a
  refine ⟨W,hW,hcW,hu,e,hsrc,hdom,he.1,he.2.1,he.2.2.1,?_⟩
  have eq (z : Line.H0 (Line.comparisonModule h hd e.isOpen e.covers e.transition 0))
      (hz : Line.Generates z) :=
    comparisonType_eq_uedaSystemType h hd e.isOpen e.covers e.transition z hred hs hY hcY hz
  refine ⟨eq,?_⟩
  intro upper lower
  obtain ⟨z,hz⟩ := he.2.1
  let ℓ := uedaSystemType h hd e.isOpen e.covers e.transition
  have lift := (curveType_iff_lifts h hd e.isOpen e.covers e.transition z hz ℓ).mp (eq z hz)
  have stage (k : ℕ) (hk : ℓ = ↑(k+1 : ℕ)) := by
    have ht : comparisonType h hd e.isOpen e.covers e.transition z = (ℓ : ℝ≥0∞) := eq z hz
    rw [hk,ENat.toENNReal_coe] at ht
    exact (comparisonType_iff_uedaOrder h hd e.isOpen e.covers e.transition z
      hred hs hY hcY hz k).mp ht
  exact he.2.2.2 ℓ (fun k hk => upper k (stage k hk).1 (stage k hk).2)
    (fun k hk => lower k (stage k hk).1 (stage k hk).2) z hz lift

end DivisorNeighborhoods.VersionSeven
