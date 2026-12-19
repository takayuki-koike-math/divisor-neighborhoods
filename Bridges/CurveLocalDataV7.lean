module

public import Bridges.CurveUedaV7

/-!
# Local data on the curve in Theorem 1.3 (2)

The two estimates in the existence theorem of Ueda may have different
constants at different points. In the constancy theorem it suffices to
obtain a constant near each point of the curve. Both cited results still
concern one function on a punctured neighborhood of the whole curve.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open CategoryTheory Kahler Assembly Asymptotics
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)

section Growth

variable {Y : Set X} (hY : IsClosed Y) (d : X → ℝ) (m : ℕ)

/-- The existence input of lines 325–328, with the comparability
constants for the distance estimate chosen locally along the curve. -/
def UedaUpperLocal : Prop :=
  ∀ β : ℝ, (m : ℝ) < β →
    ∃ U : Set X, ∃ hU : IsOpen U, Y ⊆ U ∧
      let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
      letI := (Atlas.open_pure h P).charted
      let p := (Subtype.val : P → X)
      ∃ Φ : P → ℝ, ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ Φ ∧
        (∀ x, (complexHessian 2 Φ x).PosDef) ∧
        ∀ y ∈ Y, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in comap p (𝓝 y),
          c * d (p x) ^ (-β) ≤ Φ x ∧ Φ x ≤ C * d (p x) ^ (-β)

/-- In the constancy input of lines 1404–1406 we require only the
germ of the conclusion at each point. The function and the little-o
assumption are on a punctured neighborhood of the entire curve. -/
def UedaLowerLocal : Prop :=
  ∀ c : ℝ, 0 < c → c < (m : ℝ) →
    ∀ U : Set X, ∀ hU : IsOpen U, Y ⊆ U →
      let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
      let p := (Subtype.val : P → X)
      ∀ Φ : P → ℝ, Plurisubharmonic (Atlas.open_pure h P) Φ univ →
        Φ =o[comap p (𝓝ˢ Y)] (fun x => d (p x) ^ (-c)) →
        ∀ y ∈ Y, ∃ a : ℝ, ∀ᶠ x in comap p (𝓝 y), Φ x = a

/-- Use one finite subcover for both inequalities. -/
theorem UedaUpperLocal.uniform (hk : IsCompact Y) (hd : ∀ x, 0 ≤ d x)
    (hu : UedaUpperLocal h hY d m) : UedaUpper h hY d m := by
  intro β hβ
  obtain ⟨U,hU,hYU,Φ,hs,hp,he⟩ := hu β hβ
  let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
  let p := (Subtype.val : P → X)
  let r (x : P) := d (p x) ^ (-β)
  have hr (x : P) : 0 ≤ r x := Real.rpow_nonneg (hd _) _
  let S (N : ℕ) := {z : X | ∀ x : P, p x = z →
    0 < N ∧ (↑N : ℝ)⁻¹ * r x ≤ Φ x ∧ Φ x ≤ (↑N : ℝ) * r x}
  have hcov : Y ⊆ ⋃ N, interior (S N) := by
    intro y hy
    obtain ⟨c,C,hc,_,he'⟩ := he y hy
    obtain ⟨n,hn⟩ := exists_nat_gt (max c⁻¹ C)
    have hn' := lt_of_le_of_lt (le_max_left _ _) hn
    have hle : (n : ℝ)⁻¹ ≤ c := by
      simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hc) hn'.le
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    change ∀ᶠ z in 𝓝 y, ∀ x : P, p x = z →
      0 < n ∧ (↑n : ℝ)⁻¹ * r x ≤ Φ x ∧ Φ x ≤ (↑n : ℝ) * r x
    rw [← eventually_comap]
    filter_upwards [he'] with x hx
    exact ⟨Nat.cast_pos.mp ((inv_pos.mpr hc).trans hn'),
      (mul_le_mul_of_nonneg_right hle (hr x)).trans hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) (hr x))⟩
  obtain ⟨s,hsub⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_interior) hcov
  let N := s.sup id + 1
  have hN : 0 < (N : ℝ) := by unfold N; positivity
  refine ⟨U,hU,hYU,Φ,hs,hp,(N : ℝ)⁻¹,N,inv_pos.mpr hN,hN,?_⟩
  rw [eventually_comap,eventually_nhdsSet_iff_forall]
  intro y hy
  obtain ⟨n,hn,hyn⟩ := mem_iUnion₂.mp (hsub hy)
  have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr ((Finset.le_sup (f := id) hn).trans (Nat.le_succ _))
  filter_upwards [isOpen_interior.eventually_mem hyn] with z hz
  intro x hx
  obtain ⟨hn',hlo,hhi⟩ := (show z ∈ S n from interior_subset hz) x hx
  have hle : (N : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hnN
  exact ⟨(mul_le_mul_of_nonneg_right hle (hr x)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hnN (hr _))⟩

/-- Constants obtained in overlapping neighborhoods agree when the
overlap meets Y, since no neighborhood of such a point lies in Y.
Connectedness then gives one constant on a smaller punctured neighborhood. -/
theorem UedaLowerLocal.uniform (hc : IsConnected Y) (hi : interior Y = ∅)
    (hl : UedaLowerLocal h hY d m) : UedaLower h hY d m := by
  intro c hc₀ hcm U hU hYU P p Φ hp he
  have loc (y : Y) : ∃ a : ℝ, ∃ V : Set X, IsOpen V ∧ y.val ∈ V ∧ V ⊆ U ∧
      ∀ x : P, p x ∈ V → Φ x = a := by
    obtain ⟨a,ha⟩ := hl c hc₀ hcm U hU hYU Φ hp he y.val y.property
    rw [eventually_comap] at ha
    obtain ⟨V,hV,ho,hy⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds (hYU y.property)) ha)
    exact ⟨a,V,ho,hy,fun _ hx => (hV hx).1,fun x hx => (hV hx).2 x rfl⟩
  choose a V ho hmem hsub heq using loc
  have ha : IsLocallyConstant a := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [(continuous_subtypeVal.tendsto y).eventually
      ((ho y).eventually_mem (hmem y))] with z hz
    have hne : ¬ V y ∩ V z ⊆ Y := by
      intro h
      have hi' : z.val ∈ interior Y := interior_maximal h ((ho y).inter (ho z)) ⟨hz,hmem z⟩
      rw [hi] at hi'
      exact hi'
    obtain ⟨q,⟨hq,hq'⟩,hqY⟩ := not_subset.mp hne
    let x : P := ⟨q,hsub y hq,hqY⟩
    exact (heq z x hq').symm.trans (heq y x hq)
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hc
  obtain ⟨q,hq⟩ := hc.nonempty
  let z : Y := ⟨q,hq⟩
  refine ⟨⋃ y, V y,isOpen_iUnion ho,fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem _⟩,
    iUnion_subset hsub,a z,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp hx
  exact (heq y x hy).trans (ha.apply_eq_of_preconnectedSpace _ _)

end Growth

section Frames

variable {Y : Set X} (hs : IsSubmanifold A Y) {I K : Type} {V : K → Set X}

/-- Holomorphic frames of the restricted divisor line in its given
trivializations. The changes of frame have modulus one. Their local
constancy and the unitary cocycle are proved below. -/
structure UnitaryOnCurve
    (L : letI := h.charted
         DivisorNeighborhoods.Flat.LineCocycle (E := H 2) V)
    (U : I → Set Y) where
  index : I → K
  sub : ∀ i (x : Y), x ∈ U i → x.val ∈ V (index i)
  a : I → Y → ℂ
  good : ∀ i x, x ∈ U i → hs.atlas.Good (a i) x
  ne : ∀ i x, x ∈ U i → a i x ≠ 0
  unit : letI := h.charted
    ∀ i j x, x ∈ U i → x ∈ U j →
      ‖L.g (index i) (index j) x.val * a j x / a i x‖ = 1

variable {h hs}
    {L : letI := h.charted
         DivisorNeighborhoods.Flat.LineCocycle (E := H 2) V}
    {U : I → Set Y} (u : UnitaryOnCurve h hs L U)

namespace UnitaryOnCurve

def transition (i j : I) (x : Y) : ℂ :=
  letI := h.charted
  L.g (u.index i) (u.index j) x.val * u.a j x / u.a i x

/-- Restrict the holomorphic change of divisor frame using ANNS
III.2.8(ii), and multiply by the quotient of the two units on Y. -/
theorem good_transition {i j : I} {x : Y} (hi : x ∈ U i) (hj : x ∈ U j) :
    hs.atlas.Good (u.transition i j) x := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨f,hf,ef⟩ := hs.extension_iff.mp (u.good i x hi)
  obtain ⟨g,hg,eg⟩ := hs.extension_iff.mp (u.good j x hj)
  let t := L.g (u.index i) (u.index j)
  have ht : A.Good t x.val :=
    (Atlas.good_iff (h.admitted _) (h.mem _)).mpr (Coordinates.analytic_pull
      ((L.hol _ _).contMDiffAt (((L.isOpen _).inter (L.isOpen _)).mem_nhds
        ⟨u.sub i x hi,u.sub j x hj⟩)))
  refine hs.extension_iff.mpr ⟨fun z => t z * g z / f z,?_,?_⟩
  · let e := (A.chart x.val).e
    have h₁ : AnalyticAt ℂ (t ∘ e.symm) (e x.val) := ht
    have h₂ : AnalyticAt ℂ (g ∘ e.symm) (e x.val) := hg
    have h₃ : AnalyticAt ℂ (f ∘ e.symm) (e x.val) := hf
    apply (h₁.mul h₂).div h₃
    rw [Function.comp_apply,e.left_inv (A.mem _)]
    exact (ef.self_of_nhds).trans_ne (u.ne i x hi)
  filter_upwards [ef,eg] with y hy hy'
  change t y.val * g y.val / f y.val = t y.val * u.a j y / u.a i y
  simp only [Function.comp_apply] at hy hy'
  rw [hy,hy']

/-- The maximum modulus principle in the intrinsic curve atlas.
In particular no local constancy hypothesis is needed on the overlap. -/
theorem locally_constant (ho : ∀ i, IsOpen (U i)) (i j : I) :
    IsLocallyConstant (fun x : ↥(U i ∩ U j) => u.transition i j x.val) := by
  let := h.charted
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let q := x.val
  let e := (hs.atlas.chart q).e
  let f := u.transition i j
  have hx : q ∈ e.source := hs.atlas.mem q
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e q) :=
    u.good_transition x.property.1 x.property.2
  have ht : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  have hm : IsLocalMax (norm ∘ (f ∘ e.symm)) (e q) := by
    filter_upwards [ht.eventually (((ho i).inter (ho j)).eventually_mem x.property)] with z hz
    change ‖f (e.symm z)‖ ≤ ‖f (e.symm (e q))‖
    rw [e.left_inv hx]
    exact le_of_eq ((u.unit i j _ hz.1 hz.2).trans (u.unit i j q x.property.1 x.property.2).symm)
  have hd := ha.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt)
  have he := Complex.eventually_eq_of_isLocalMax_norm hd hm
  have hq := continuous_subtypeVal.tendsto x
  filter_upwards [hq.eventually ((e.continuousAt hx).eventually he),
    hq.eventually (e.open_source.eventually_mem hx)] with y hy hy'
  simpa only [Function.comp_apply,e.left_inv hy',e.left_inv hx] using hy

theorem cocycle (ho : ∀ i, IsOpen (U i)) :
    ∃ b : Ueda.Flat.Cocycle U, ∃ c : CurveFlatFrames h hs L U b,
      c.index = u.index ∧ c.a = u.a ∧
      ∀ i j x, x ∈ U i → x ∈ U j → b.toComplex U i j x = u.transition i j x :=
  curve_frames_of_unitary h hs U L u.index u.a u.sub u.good u.ne u.unit (u.locally_constant ho)

end UnitaryOnCurve
end Frames

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

/-- The infimum formula for v7. The two external results of Ueda
are used only at positive finite type, with local conclusions at
each point of the compact connected curve. -/
def CurveLocalFormula (hY : IsCompact (supportOf A D))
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
  ((∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaUpperLocal h hY.isClosed d (k+1)) →
   (∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaLowerLocal h hY.isClosed d (k+1)) →
   ∀ H₀ : Reference (F.frames.bundle h),
     (ℓ : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
       (H₀.radius F.cover (F.frames.equations h))))

theorem UedaFormula.local_inputs (hY : IsCompact (supportOf A D))
    (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W) (hu : UedaFormula h hd hY ho hc b) :
    CurveLocalFormula h hd hY ho hc b := by
  let F := WeilFrames.choose A hd
  have hn (z : X) : 0 ≤ surfaceDistance h (supportOf A D) z := by
    unfold surfaceDistance
    have le (g : PseudoMetricSpace X) : 0 ≤ @Metric.infDist X g z (supportOf A D) :=
      @Metric.infDist_nonneg X g _ _
    exact le _
  refine ⟨hu.1,?_⟩
  intro upper lower
  exact hu.2 (fun k hk hk' => (upper k hk hk').uniform h hY.isClosed _ _ hY hn)
    (fun k hk hk' => (lower k hk hk').uniform h hY.isClosed _ _ hcY F.frames.empty_interior)

/-- Theorem 1.3 (2) with the fixed flat structure given by unitary
changes of holomorphic frame on Y. Construct the cocycle and its
extension. Neither the growth constants nor the constant in the
conclusion of Ueda's second theorem must be uniform in the inputs. -/
theorem theorem_1_3_2_local_data_v7
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} (ho : ∀ i, IsOpen (U i))
    (hc : ∀ y : supportOf A D, ∃ i, y ∈ U i) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    ∀ u : UnitaryOnCurve h hs (F.frames.bundle h) U,
    ∃ t : Ueda.Flat.Cocycle U,
    (∀ i j x, x ∈ U i → x ∈ U j → t.toComplex U i j x = u.transition i j x) ∧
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
    CurveLocalFormula h hd hY ho' hc' b := by
  let := h.charted
  intro F Y u
  obtain ⟨t,a,_,_,ht⟩ := u.cocycle ho
  obtain ⟨W,hW,hcW,hu,e,hsrc,hdom,he⟩ :=
    theorem_1_3_2_ueda_v7 h hd hred hs hk hY hcY ho hc t a
  exact ⟨t,ht,W,hW,hcW,hu,e,hsrc,hdom,he.1,he.2.1,he.2.2.1,
    UedaFormula.local_inputs h hd hY hcY _ _ _ he.2.2.2⟩

end DivisorNeighborhoods.VersionSeven
