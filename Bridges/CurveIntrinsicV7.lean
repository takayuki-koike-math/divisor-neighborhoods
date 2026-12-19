module

public import Bridges.CurveGrowthV7

/-!
# The usual order in Theorem 1.3 (2), lines 319–328 of v7

A defining system can be given with its own unitary multipliers. Compare
its differentials along the curve with a system of order one for the fixed
flat structure. The local ratios are holomorphic and their absolute values
agree. Compactness and the maximum principle allow constant changes on a
refinement, without changing the order of the error terms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open Bundle Kahler Assembly CurveEquations
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)

/-- Local unitary multipliers are allowed to vary between connected
components of an overlap. Each displayed equation holds as a germ
with a constant multiplier. -/
def intrinsicOrder (Y : Set X) (n : ℕ) : Prop :=
  letI := h.charted
  ∃ (J : Type) (_ : Finite J) (a : J → Transverse Y),
    (∀ q : Y, ∃ j, q.val ∈ (a j).V) ∧
    ∀ j k (q : Y), q.val ∈ (a j).V → q.val ∈ (a k).V →
      ∃ c : ℂ, ‖c‖ = 1 ∧
      ∃ g : X → ℂ, (∀ᶠ x in 𝓝 q.val, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ g x) ∧
        ∀ᶠ x in 𝓝 q.val, c * (a k).f x - (a j).f x = ((a j).f x)^(n+1) * g x

def intrinsicType (Y : Set X) : ℕ∞ :=
  ⨆ m : ℕ, ⨆ (_ : intrinsicOrder h Y (m+1)), ((m : ℕ∞) + 1)

theorem transverseOrder.intrinsic {Y : Set X} {I : Type} {U : I → Set Y}
    {t : Ueda.Flat.Cocycle U} {n : ℕ} (ht : transverseOrder h Y t n) : intrinsicOrder h Y n := by
  let := h.charted
  obtain ⟨J,_,i,a,hc,_,he⟩ := ht
  exact ⟨J,inferInstance,a,hc,fun j k q hj hk =>
    ⟨_,t.toComplex_unit U (i j) (i k) q,he j k q hj hk⟩⟩

namespace CurveEquations

section Derivative

variable [ChartedSpace (H 2) X] {Y : Set X}

def Transverse.normal (a : Transverse Y) (q : Y) : H 2 →L[ℂ] ℂ :=
  fderiv ℂ (a.f ∘ (chartAt (H 2) q.val).symm) (chartAt (H 2) q.val q.val)

/-- Multiplication by a holomorphic function at a zero of the equation. -/
theorem Transverse.normal_mul (a b : Transverse Y) (q : Y)
    (ha : q.val ∈ a.V)
    (u : X → ℂ) (hu : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ u q.val)
    (he : ∀ᶠ z in 𝓝 q.val, b.f z = u z * a.f z) :
    b.normal q = u q.val • a.normal q := by
  let c := chartAt (H 2) q.val
  have hc : q.val ∈ c.source := mem_chart_source _ _
  have eq : b.f ∘ c.symm =ᶠ[𝓝 (c q.val)] (u ∘ c.symm) * (a.f ∘ c.symm) :=
    (ChartStalk.tendsto hc).eventually he
  have hd := Coordinates.analytic_pull (a.hol.contMDiffAt (a.isOpen.mem_nhds ha))
  have hu' := Coordinates.analytic_pull hu
  change fderiv ℂ (b.f ∘ c.symm) (c q.val) = _
  rw [eq.fderiv_eq,fderiv_mul hu'.differentiableAt hd.differentiableAt,
    Function.comp_apply,Function.comp_apply,c.left_inv hc,(a.locus _ ha).mp q.property]
  ext v
  simp [Transverse.normal]

theorem Transverse.normal_transition (a b : Transverse Y) (q : Y)
    (ha : q.val ∈ a.V) {n : ℕ} (hn : 0 < n)
    {c : ℂ} (hc : ‖c‖ = 1) {g : X → ℂ}
    (hg : ∀ᶠ x in 𝓝 q.val, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ g x)
    (he : ∀ᶠ x in 𝓝 q.val, c * b.f x - a.f x = (a.f x)^(n+1) * g x) :
    a.normal q = c • b.normal q := by
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  let u := fun z => c⁻¹ * (1 + a.f z ^ n * g z)
  have hu : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ u q.val :=
    contMDiffAt_const.mul (contMDiffAt_const.add
      (((a.hol.contMDiffAt (a.isOpen.mem_nhds ha)).pow n).mul hg.self_of_nhds))
  have hz : u q.val = c⁻¹ := by
    simp [u,(a.locus _ ha).mp q.property,zero_pow hn.ne']
  rw [a.normal_mul b q ha u hu _,hz,smul_smul,mul_inv_cancel₀ hc',one_smul]
  filter_upwards [he] with z hz'
  unfold u
  rw [mul_assoc,← div_eq_inv_mul,eq_div_iff hc',mul_comm (b.f z),sub_eq_iff_eq_add.mp hz']
  ring

end Derivative

/-- Maximum principle for a compact smooth curve in the ANNS atlas.
The different local ratios need only have equal moduli on overlaps. -/
private theorem ratio_rigidity {Y : Set X} (hs : IsSubmanifold A Y)
    (hY : IsCompact Y) (hcY : IsConnected Y)
    (U : Y → Set Y) (hu : ∀ i, IsOpen (U i)) (hm : ∀ i, i ∈ U i)
    (r : Y → Y → ℂ) (hg : ∀ i q, q ∈ U i → hs.atlas.Good (r i) q)
    (hn : ∀ i j q, q ∈ U i → q ∈ U j → ‖r i q‖ = ‖r j q‖) :
    ∀ i, ∀ᶠ z in 𝓝 i, r i z = r i i := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hcY
  let F := fun y => ‖r y y‖
  have he (i : Y) : F =ᶠ[𝓝 i] norm ∘ r i := by
    filter_upwards [(hu i).mem_nhds (hm i)] with x hx
    exact hn x i x (hm x) hx
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun i =>
    (hg i i (hm i)).continuousAt.norm.congr_of_eventuallyEq (he i)
  have hloc (i : Y) (hi : IsLocalMax F i) : ∀ᶠ z in 𝓝 i, r i z = r i i := by
    let e := (hs.atlas.chart i).e
    have hx : i ∈ e.source := hs.atlas.mem i
    have ha : AnalyticAt ℂ (r i ∘ e.symm) (e i) := hg i i (hm i)
    have hl : IsLocalMax (norm ∘ (r i ∘ e.symm)) (e i) := by
      filter_upwards [(e.tendsto_symm hx).eventually ((he i).and hi)] with z hz
      change ‖r i (e.symm z)‖ ≤ ‖r i (e.symm (e i))‖
      rw [e.left_inv hx]
      exact hz.1.symm.trans_le hz.2
    have hd := ha.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt)
    have hl' := Complex.eventually_eq_of_isLocalMax_norm hd hl
    filter_upwards [(e.continuousAt hx).eventually hl',e.open_source.eventually_mem hx] with t ht ht'
    simpa only [Function.comp_apply,e.left_inv ht',e.left_inv hx] using ht
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.continuousOn
  let T := {q | F q = F p}
  have ho : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro q hq
    change F q = F p at hq
    have hmax : IsLocalMax F q := Eventually.of_forall fun z =>
      (hp (mem_univ z)).out.trans_eq hq.symm
    filter_upwards [he q,hloc q hmax] with z hz hz'
    exact hz.trans ((congrArg norm hz').trans hq)
  have ht : IsClopen T := ⟨isClosed_eq hF continuous_const,ho⟩
  intro i
  apply hloc
  have hi : F i = F p := show i ∈ T from (ht.eq_univ ⟨p,rfl⟩).symm ▸ mem_univ i
  exact Eventually.of_forall fun z => (hp (mem_univ z)).out.trans_eq hi.symm

end CurveEquations

variable [T2Space X] [SecondCountableTopology X] {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hY : IsCompact (supportOf A D))

include hred hY in
/-- Compare two transverse equations in a common divisor frame using
the local divisibility of (4.6). -/
private theorem local_ratio (F : WeilFrames A D) (p : supportOf A D) :
    letI := h.charted
    let Y := supportOf A D
    ∀ a b : Transverse Y, p.val ∈ a.V → p.val ∈ b.V →
    ∃ V : Set X, IsOpen V ∧ p.val ∈ V ∧ V ⊆ a.V ∩ b.V ∧
    ∃ r : X → ℂ, ∀ z ∈ V, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ r z ∧ r z ≠ 0 ∧
      b.f z = r z * a.f z := by
  let := h.charted
  let := h.complex ∞
  intro Y a b ha hb
  obtain ⟨u,hu⟩ := transverse_factor h hred hY F p.property (F.mem _) a ha
  obtain ⟨v,hv⟩ := transverse_factor h hred hY F p.property (F.mem _) b hb
  obtain ⟨V,hV,ho,hp⟩ := mem_nhds_iff.mp
    (inter_mem ((a.isOpen.inter b.isOpen).mem_nhds ⟨ha,hb⟩) (hu.and hv))
  refine ⟨V,ho,hp,fun _ hz => (hV hz).1,fun z => u z / v z,?_⟩
  intro z hz
  obtain ⟨_,⟨hu',hu₀,hea⟩,hv',hv₀,heb⟩ := hV hz
  refine ⟨hu'.div₀ hv' hv₀,div_ne_zero hu₀ hv₀,?_⟩
  rw [heb,hea]
  field_simp

include hd hred hs hY in
/-- Change the multipliers of a positive-order system to the fixed
unitary cocycle. The reference system is needed only to first order. -/
theorem intrinsicOrder.fixed (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} {t : Ueda.Flat.Cocycle U}
    (ht : transverseOrder h (supportOf A D) t 1)
    {n : ℕ} (hn : 0 < n) (horder : intrinsicOrder h (supportOf A D) n) :
    transverseOrder h (supportOf A D) t n := by
  let := h.charted
  let := h.complex ∞
  let F := WeilFrames.choose A hd
  let Y := supportOf A D
  obtain ⟨J,_,a,ha,ea⟩ := horder
  obtain ⟨K,_,i,b,hb,hub,eb⟩ := ht
  choose j hj using ha
  choose k hk using hb
  choose W hW hmem hsub r hr using fun p : Y =>
    local_ratio h hred hY F p (a (j p)) (b (k p)) (hj p) (hk p)
  let V (p : Y) := (Subtype.val : Y → X) ⁻¹' W p
  have hv (p : Y) : IsOpen (V p) := (hW p).preimage continuous_subtypeVal
  have hgood (p q : Y) (hq : q ∈ V p) : hs.atlas.Good (r p ∘ Subtype.val) q := by
    refine hs.extension_iff.mpr ⟨r p,?_,Eventually.of_forall fun _ => rfl⟩
    exact (Atlas.good_iff (h.admitted _) (h.mem _)).mpr
      (Coordinates.analytic_pull (hr p q.val hq).1)
  have he (p q : Y) (hq : q ∈ V p) :
      (b (k p)).normal q = r p q.val • (a (j p)).normal q := by
    apply Transverse.normal_mul _ _ _ (hsub p hq).1 _ (hr p _ hq).1
    filter_upwards [(hW p).eventually_mem hq] with z hz
    exact (hr p z hz).2.2
  have change_ratio (p s q : Y) (hp : q ∈ V p) (hs' : q ∈ V s)
      (c : ℂ) (hc : ‖c‖ = 1) (e : (a (j p)).normal q = c • (a (j s)).normal q) :
      r p q.val * c = t.toComplex U (i (k p)) (i (k s)) q * r s q.val := by
    obtain ⟨g,hg,hg'⟩ := eb _ _ q (hsub p hp).2 (hsub s hs').2
    have htr := Transverse.normal_transition (b (k p)) (b (k s)) q (hsub p hp).2
      Nat.one_pos (t.toComplex_unit U _ _ q) hg hg'
    have hn' : (a (j s)).normal q ≠ 0 := (a (j s)).regular _ (hsub s hs').1 q.property
    apply smul_left_injective ℂ hn'
    rw [he p q hp,he s q hs',e,smul_smul,smul_smul] at htr
    exact htr
  have hnorm (p s q : Y) (hp : q ∈ V p) (hs' : q ∈ V s) :
      ‖r p q.val‖ = ‖r s q.val‖ := by
    obtain ⟨c,hc,g,hg,hg'⟩ := ea _ _ q (hsub p hp).1 (hsub s hs').1
    have e := Transverse.normal_transition (a (j p)) (a (j s)) q
      (hsub p hp).1 hn hc hg hg'
    have hnr := congrArg norm (change_ratio p s q hp hs' c hc e)
    rwa [norm_mul,hc,mul_one,norm_mul,t.toComplex_unit,one_mul] at hnr
  have hconst := ratio_rigidity hs hY hcY V hv hmem (fun p => r p ∘ Subtype.val) hgood hnorm
  have ref (p : Y) : ∃ B : Set X, IsOpen B ∧ p.val ∈ B ∧ B ⊆ W p ∧
      ∀ q : Y, q.val ∈ B → r p q.val = r p p.val := by
    have h' := (eventually_nhds_subtype_iff Y p (fun x => r p x = r p p.val)).mp (hconst p)
    rw [eventually_nhdsWithin_iff] at h'
    obtain ⟨B,hB,hBo,hp⟩ := mem_nhds_iff.mp (inter_mem ((hW p).mem_nhds (hmem p)) h')
    exact ⟨B,hBo,hp,fun _ hx => (hB hx).1,fun q hq => (hB hq).2 q.property⟩
  choose B ho hm hbw hr' using ref
  have cov : Y ⊆ ⋃ p : Y, B p := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
  obtain ⟨S,hS⟩ := hY.elim_finite_subcover B ho cov
  let d (p : Y) := r p p.val
  have hne (p : Y) : d p ≠ 0 := (hr p _ (hmem p)).2.1
  have hba (p : Y) : B p ⊆ (a (j p)).V := fun _ hz => (hsub p (hbw p hz)).1
  let A' (p : Y) := quotient Y (ho p) (a (j p)).f (fun _ => (d p)⁻¹)
    ((a (j p)).hol.mono (hba p)) contMDiffOn_const (fun _ _ => inv_ne_zero (hne p))
    (fun _ hx => (a (j p)).locus _ (hba p hx))
    (fun _ hx => (a (j p)).regular _ (hba p hx))
  refine ⟨S,inferInstance,fun p => i (k p.val),fun p => A' p.val,?_,?_,?_⟩
  · intro q
    obtain ⟨p,hp,hq⟩ := mem_iUnion₂.mp (hS q.property)
    exact ⟨⟨p,hp⟩,hq⟩
  · intro p q hp
    exact hub _ _ (hsub p.val (hbw p.val hp)).2
  intro P R q hp hs'
  let p := P.val
  let s := R.val
  obtain ⟨c,hc,g,hg,hg'⟩ := ea _ _ q (hba p hp) (hba s hs')
  have e := Transverse.normal_transition (a (j p)) (a (j s)) q
    (hba p hp) hn hc hg hg'
  have htr := change_ratio p s q (hbw p hp) (hbw s hs') c hc e
  rw [hr' p q hp,hr' s q hs'] at htr
  change d p * c = _ * d s at htr
  refine ⟨fun z => d p * g z / (d p)^(n+1),?_,?_⟩
  · exact hg.mono fun _ hz => (contMDiffAt_const.mul hz).div₀ contMDiffAt_const
      (pow_ne_zero _ (hne p))
  filter_upwards [hg'] with z hz
  change t.toComplex U (i (k p)) (i (k s)) q * ((a (j s)).f z / (d s)⁻¹) -
      (a (j p)).f z / (d p)⁻¹ = ((a (j p)).f z / (d p)⁻¹)^(n+1) * _
  rw [div_inv_eq_mul,div_inv_eq_mul,mul_comm _ (d s),← mul_assoc,← htr,mul_pow]
  calc
    _ = d p * (c * (a (j s)).f z - (a (j p)).f z) := by ring
    _ = _ := by rw [hz]; field_simp [hne p]

include hd hred hs hY in
/-- In every positive order the unrestricted and fixed multipliers give
the same condition, once the fixed structure has a first-order system. -/
theorem intrinsicType_eq_transverseType (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} {t : Ueda.Flat.Cocycle U}
    (ht : transverseOrder h (supportOf A D) t 1) :
    intrinsicType h (supportOf A D) = transverseType h (supportOf A D) t := by
  unfold intrinsicType transverseType
  apply iSup_congr
  intro m
  have e : intrinsicOrder h (supportOf A D) (m+1) ↔
      transverseOrder h (supportOf A D) t (m+1) :=
    ⟨intrinsicOrder.fixed h hd hred hs hY hcY ht (Nat.succ_pos _),transverseOrder.intrinsic h⟩
  rw [e]

include hred hs hY in
/-- Compare a defining system having arbitrary unitary multipliers
to the prescribed generator of v7 on the actual infinitesimal neighborhoods. -/
theorem intrinsicOrder_iff_lift
    (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    let Y := supportOf A D
    let t := Line.reduce Y b
    (∀ m : ℕ, intrinsicOrder h Y (m+1) ↔
      ∃ τ : Line.H0 (Line.comparisonModule h hd ho hc b m),
        Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = τ₀) ∧
    transverseType h Y t = intrinsicType h Y ∧
    comparisonType h hd ho hc b τ₀ = (intrinsicType h Y : ℝ≥0∞) := by
  intro Y t
  have hagree (i j : I) (q : Y) (hi : q.val ∈ W i) (hj : q.val ∈ W j) :
      b.toComplex W i j q.val = t.toComplex _ i j q := by
    rw [b.toComplex_on _ _ _ _ hi hj,t.toComplex_on _ _ _ _ hi hj]
    rfl
  have fixed := uedaOrder_iff_transverseOrder h hd hred hs hY ho hc b t (fun _ => rfl) hagree
  have eq : uedaSystemType h hd ho hc b = transverseType h Y t := by
    simp only [uedaSystemType,transverseType,fixed]
    rfl
  have lift (m : ℕ) := (fixed (m+1)).symm.trans
    (uedaOrder_iff_lift h hd ho hc b τ₀ hred hs hY hcY hτ m)
  have he (m : ℕ) : transverseOrder h Y t (m+1) ↔
      ∃ τ : Line.H0 (Line.comparisonModule h hd ho hc b m),
        Line.Generates τ ∧ restrictComparison h hd ho hc b m τ = τ₀ :=
    (lift m).trans (Line.generating_lift (hy := Line.supportAnalytic A D)
      (hF := (Line.divisorCommon h hd ho hc b).covers) h hτ m)
  have ht : transverseOrder h Y t 1 :=
    (he 0).mpr (not_not.mp (lift_zero h hd ho hc b τ₀ hτ))
  have et := intrinsicType_eq_transverseType h hd hred hs hY hcY ht
  refine ⟨fun m => ?_,et.symm,?_⟩
  · refine Iff.trans ?_ (he m)
    exact ⟨intrinsicOrder.fixed h hd hred hs hY hcY ht (Nat.succ_pos _),transverseOrder.intrinsic h⟩
  rw [et,← eq]
  exact comparisonType_eq_uedaSystemType h hd ho hc b τ₀ hred hs hY hcY hτ

/-- The two finite-type citations, for the intrinsic Ueda type of the
curve alone. The flat extension and generator do not enter them. -/
def UedaGrowthAtType (Y : Set X) (hclosed : IsClosed Y) : Prop :=
  ∀ k : ℕ, intrinsicType h Y = ↑(k+1 : ℕ) →
    UedaUpperTransverse h hclosed (k+1) ∧ UedaLowerTransverse h hclosed (k+1)

variable [ConnectedSpace X]

include hred hs in
/-- Theorem 1.3 (2), with the type used in both citations given by
the defining equations alone. This works with the extension fixed in v7. -/
theorem theorem_1_3_2_intrinsic_v7
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀)
    (ueda : UedaGrowthAtType h (supportOf A D) hY.isClosed) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    comparisonType h hd ho hc b τ₀ = (intrinsicType h Y : ℝ≥0∞) ∧
    ∀ H₀ : Reference (F.frames.bundle h),
      (intrinsicType h Y : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  intro F Y
  let t := Line.reduce Y b
  obtain ⟨he,het,hcomp⟩ := intrinsicOrder_iff_lift h hd hred hs hY hcY ho hc b τ₀ hτ
  refine ⟨hcomp,?_⟩
  have finite (k : ℕ) (h₁ : transverseOrder h Y t (k+1))
      (h₂ : ¬ transverseOrder h Y t (k+2)) :
      intrinsicType h Y = ↑(k+1 : ℕ) := by
    have lift := ((theorem_1_3_2_fixed_v7 h hd hred hs hY hk hcY ho hc b τ₀ hτ).1 τ₀ hτ).1
    have hsuccess : ¬ liftFails h hd ho hc b τ₀ k :=
      not_not.mpr ((he k).mp (h₁.intrinsic h))
    have hfail : liftFails h hd ho hc b τ₀ (k+1) := by
      rintro ⟨s,_,hs'⟩
      exact h₂ ((lift (k+1)).mpr ⟨s,hs'⟩)
    have e := (comparisonType_succ_iff h hd ho hc b τ₀ k).mpr ⟨hsuccess,hfail⟩
    rw [hcomp,← ENat.toENNReal_coe] at e
    exact ENat.toENNReal_inj.mp e
  rw [← het]
  exact theorem_1_3_2_growth_v7 h hd hred hs hY hk hcY ho hc b τ₀ hτ
    (fun k h₁ h₂ => (ueda k (finite k h₁ h₂)).1)
    (fun k h₁ h₂ => (ueda k (finite k h₁ h₂)).2)

include hred hs in
/-- Start from holomorphic frames with unitary changes on the curve.
The neighborhood extension and the generating section are both constructed.
The growth statement applies to every smooth reference metric. -/
theorem theorem_1_3_2_on_curve_v7
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {U : I → Set (supportOf A D)} (ho : ∀ i, IsOpen (U i))
    (hc : ∀ y : supportOf A D, ∃ i, y ∈ U i) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    UnitaryOnCurve h hs (F.frames.bundle h) U →
    UedaGrowthAtType h Y hY.isClosed →
    ∀ H₀ : Reference (F.frames.bundle h),
      (intrinsicType h Y : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  intro F Y u ueda
  obtain ⟨_,_,_,_,_,_,e,_,_,_,⟨τ₀,hτ⟩,_⟩ :=
    theorem_1_3_2_local_data_v7 h hd hred hs hk hY hcY ho hc u
  exact (theorem_1_3_2_intrinsic_v7 h hd hred hs hY hk hcY e.isOpen e.covers
    e.transition τ₀ hτ ueda).2

end DivisorNeighborhoods.VersionSeven
