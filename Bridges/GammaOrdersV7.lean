module

public import Bridges.GammaFlatV7

/-!
# Infinite type on the non-torsion fibers in Theorem 1.2

Implement the successive elimination of the obstruction in the criterion
cited in v7, for the three specific transverse changes in the suspension.
Only finite orders are used. The neighborhoods may shrink with the order.
-/

@[expose] public section
noncomputable section

namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set
open Kahler Exterior Coefficients VersionSeven.CurveEquations Projection
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

namespace SuspensionCharts

section Correction
open Polynomial

/-- At degree m = n + 2 the correction to a transverse equation
has coefficient u satisfying (z^m - z)u = -R(0). -/
theorem correction (z : Circle) (hn : ¬RootParameter z) (n : ℕ) :
    ∃ L R : Polynomial ℂ, L.eval 0 = 1 ∧ ∀ w : ℂ,
      holonomy z w * L.eval (holonomy z w) =
        (z : ℂ) * (w * L.eval w) + w^(n+2) * R.eval w := by
  induction n with
  | zero => exact ⟨1,1,by simp,fun w => by simp [holonomy]⟩
  | succ n ih =>
    obtain ⟨L,R,hL,hR⟩ := ih
    have hd : (z : ℂ)^(n+2) - z ≠ 0 := by
      intro h
      apply hn
      refine ⟨n+1,by omega,Subtype.ext ?_⟩
      rw [Circle.coe_pow,Circle.coe_one]
      apply mul_right_cancel₀ (Circle.coe_ne_zero z)
      rw [← pow_succ,one_mul]
      exact sub_eq_zero.mp h
    let u := -R.eval 0 / ((z : ℂ)^(n+2) - z)
    let B := R + C u * ((C (z : ℂ) + X)^(n+2) - C (z : ℂ))
    have hB : B.eval 0 = 0 := by
      simp [B,u,div_mul_cancel₀ _ hd]
    have hdvd : X ∣ B := by
      simpa using (dvd_iff_isRoot.mpr (show IsRoot B 0 from hB))
    obtain ⟨Q,hQ⟩ := hdvd
    refine ⟨L + C u * X^(n+1),Q,by simp [hL],fun w => ?_⟩
    have hw : R.eval w + u * (((z : ℂ) + w)^(n+2) - z) = w * Q.eval w := by
      simpa [B] using congrArg (eval w) hQ
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [mul_add,hR,mul_left_comm (holonomy z w) u,← pow_succ',
      show holonomy z w = w * ((z : ℂ) + w) by unfold holonomy; ring,mul_pow]
    linear_combination w^(n+2) * hw

section Equations

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (H 2) Z]
    {Y : Set Z} {L R : Polynomial ℂ}

private theorem eval_hol (P : Polynomial ℂ) {f : Z → ℂ} {x : Z}
    (hf : ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ f x) :
    ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (fun y => P.eval (f y)) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [eval_add]; exact hP.add hQ
  | monomial n c =>
    simp only [eval_monomial]
    exact contMDiffAt_const.mul (hf.pow n)

/-- Change the defining equations by units, shrinking only off Y. -/
private def changeEquation (a : Transverse Y) (hL : L.eval 0 = 1) : Transverse Y where
  V := interior {x | x ∈ a.V ∧ L.eval (a.f x) ≠ 0}
  isOpen := isOpen_interior
  f x := a.f x * L.eval (a.f x)
  hol := by
    intro x hx
    have hf := a.hol.contMDiffAt (a.isOpen.mem_nhds (interior_subset hx).1)
    exact (hf.mul (eval_hol L hf)).contMDiffWithinAt
  locus := by
    intro x hx
    obtain ⟨hm,hn⟩ := interior_subset hx
    simp [a.locus x hm,hn]
  regular := by
    intro x hx hy
    let c := chartAt (H 2) x
    have hc : x ∈ c.source := mem_chart_source _ _
    have hm : x ∈ a.V := (interior_subset hx).1
    have hf := a.hol.contMDiffAt (a.isOpen.mem_nhds hm)
    let u := fun y => L.eval (a.f y)
    have hd := Coordinates.analytic_pull hf
    have hu := Coordinates.analytic_pull (eval_hol L hf)
    change fderiv ℂ ((a.f ∘ c.symm) * (u ∘ c.symm)) (c x) ≠ 0
    rw [fderiv_mul hd.differentiableAt hu.differentiableAt,Function.comp_apply,
      Function.comp_apply,c.left_inv hc,(a.locus x hm).mp hy,hL]
    intro he
    apply a.regular x hm hy
    ext v
    simpa using congrArg (fun d : H 2 →L[ℂ] ℂ => d v) he

private theorem change_mem (a : Transverse Y) (hL : L.eval 0 = 1)
    {x : Z} (hy : x ∈ Y) (hx : x ∈ a.V) : x ∈ (changeEquation a hL).V := by
  have hf := a.hol.contMDiffAt (a.isOpen.mem_nhds hx)
  have h₀ : L.eval (a.f x) ≠ 0 := by simp [(a.locus x hx).mp hy,hL]
  exact mem_interior_iff_mem_nhds.mpr ((a.isOpen.eventually_mem hx).and
    ((eval_hol L hf).continuousAt.eventually_ne h₀))

/-- Pullback of the three alternatives of SuspensionChange to a fiber. -/
private def crossing (z : Circle) (f g : Z → ℂ) (x : Z) : Prop :=
  (g =ᶠ[𝓝 x] f) ∨ (∀ᶠ y in 𝓝 x, g y = holonomy z (f y)) ∨
    (∀ᶠ y in 𝓝 x, f y = holonomy z (g y))

private theorem corrected_overlap (a b : Transverse Y) (q : Y)
    (ha : q.val ∈ a.V) (hb : q.val ∈ b.V) {z : Circle}
    (he : crossing z a.f b.f q.val) (hL : L.eval 0 = 1) {n : ℕ}
    (hR : ∀ w : ℂ, holonomy z w * L.eval (holonomy z w) =
      (z : ℂ) * (w * L.eval w) + w^(n+2) * R.eval w) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ g : Z → ℂ,
      (∀ᶠ x in 𝓝 q.val, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ g x) ∧
      ∀ᶠ x in 𝓝 q.val, c * (b.f x * L.eval (b.f x)) - a.f x * L.eval (a.f x) =
        (a.f x * L.eval (a.f x))^(n+2) * g x := by
  have hf := (a.isOpen.eventually_mem ha).mono fun _ h =>
    a.hol.contMDiffAt (a.isOpen.mem_nhds h)
  have hg := (b.isOpen.eventually_mem hb).mono fun _ h =>
    b.hol.contMDiffAt (b.isOpen.mem_nhds h)
  have hl := (eval_hol L hf.self_of_nhds).continuousAt.eventually_ne
    (show L.eval (a.f q.val) ≠ 0 by simp [(a.locus _ ha).mp q.property,hL])
  have hz := Circle.coe_ne_zero z
  rcases he with he|he|he
  · refine ⟨1,norm_one,fun _ => 0,Eventually.of_forall (fun _ => contMDiffAt_const),?_⟩
    filter_upwards [he] with x hx
    simp [hx]
  · refine ⟨(z : ℂ)⁻¹,by simp,fun x =>
        ((z : ℂ)⁻¹ * R.eval (a.f x)) / (L.eval (a.f x))^(n+2),?_,?_⟩
    · filter_upwards [hf,hl] with x h hne
      exact (contMDiffAt_const.mul (eval_hol R h)).div₀ ((eval_hol L h).pow (n+2))
        (pow_ne_zero _ hne)
    filter_upwards [he,hl] with x hx hne
    rw [hx,hR,mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hne),mul_add,
      inv_mul_cancel_left₀ hz]
    ring
  have ht : ∀ᶠ y in 𝓝 q.val, (z : ℂ) + b.f y ≠ 0 :=
    (continuousAt_const.add hg.self_of_nhds.continuousAt).eventually_ne
      (show (z : ℂ) + b.f q.val ≠ 0 by simp [(b.locus _ hb).mp q.property,hz])
  refine ⟨z,Circle.norm_coe z,fun x =>
      -R.eval (b.f x) / (((z : ℂ) + b.f x) * L.eval (a.f x))^(n+2),?_,?_⟩
  · filter_upwards [hf,hg,hl,ht] with x h h' hne ht'
    exact (eval_hol R h').neg.div₀
      (((contMDiffAt_const.add h').mul (eval_hol L h)).pow (n+2))
      (pow_ne_zero _ (mul_ne_zero ht' hne))
  filter_upwards [he,hl,ht] with x hx hne ht'
  have eq : a.f x * L.eval (a.f x) =
      (z : ℂ) * (b.f x * L.eval (b.f x)) + b.f x^(n+2) * R.eval (b.f x) := by
    rw [hx,hR]
  have hu : a.f x * L.eval (a.f x) =
      b.f x * (((z : ℂ) + b.f x) * L.eval (a.f x)) := by
    rw [hx]; unfold holonomy; ring
  rw [sub_eq_iff_eq_add]
  conv_rhs =>
    lhs
    rw [hu,mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (mul_ne_zero ht' hne))]
  rw [eq]
  ring

end Equations

private theorem order_of_crossings {Z : Type} [TopologicalSpace Z] {A : Atlas Z}
    (k : A.Pure 2) {Y : Set Z} (hk : IsCompact Y) {z : Circle} {m : ℕ}
    {L R : Polynomial ℂ} (hL : L.eval 0 = 1)
    (hR : ∀ w : ℂ, holonomy z w * L.eval (holonomy z w) =
      (z : ℂ) * (w * L.eval w) + w^(m+2) * R.eval w) :
    letI := k.charted
    ∀ a : Y → Transverse Y, (∀ q : Y, q.val ∈ (a q).V) →
      (∀ i j (q : Y), q.val ∈ (a i).V → q.val ∈ (a j).V →
        crossing z (a i).f (a j).f q.val) →
      VersionSeven.intrinsicOrder k Y (m+1) := by
  let := k.charted
  intro a ha he
  let b := fun i => changeEquation (a i) hL
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun i => (b i).V) (fun i => (b i).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,change_mem _ hL hx (ha _)⟩)
  refine ⟨↥t,inferInstance,fun i => b i.val,?_,?_⟩
  · intro q
    obtain ⟨i,hi,hq⟩ := mem_iUnion₂.mp (ht q.property)
    exact ⟨⟨i,hi⟩,hq⟩
  · intro i j q hi hj
    have hu : q.val ∈ (a i.val).V := (interior_subset hi).1
    have hv : q.val ∈ (a j.val).V := (interior_subset hj).1
    exact corrected_overlap _ _ q hu hv (he _ _ q hu hv) hL hR

end Correction

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}
    (D : SuspensionCharts X S) (M : TubeMap T (range D.zero))
    {U : Set X} {z : Circle} {A : Atlas (F z)} {k : A.Pure 2}

/-- A small transverse disk in the sheet lies in the fiber of the
open tube. The embedding criterion of ANNS III.2.9 makes its lift
holomorphic. Differentiating the right inverse gives regularity. -/
private theorem fiber_regular (ho : IsOpen U)
    (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    (hw : A.Regular D.atlas (M.total z)) (hi : Immersive k D.pure (M.total z))
    (i : X) (x : F z) (hx : M.total z x ∈ (D.sheet i).source) :
    let f := fun y => (D.sheet i (M.total z y)).2
    fderiv ℂ (f ∘ (k.coord x).symm) (k.coord x x) ≠ 0 := by
  let j := M.total z
  have hj : Atlas.Embedding A D.atlas j := by
    refine ⟨fun y => ?_, M.embedding.comp (T.embedding z)⟩
    exact (Atlas.immersionAt_iff (hw y) (k.admitted y) (D.pure.admitted (j y))
      (k.mem y) (D.pure.mem (j y))).mpr (hi y)
  let a := D.sheet i
  let p := a (j x)
  let r := p.2
  let s := fun w : ℂ => (p.1,w)
  have hs : Atlas.line.RegularAt (model S) s r := by
    have hp : Atlas.line.RegularAt (curveFamily S) (fun _ => p.1) r :=
      (Atlas.regularAt_iff (F := fun _ : ℂ => p.1) ((curveFamily S).admits_chart _)
        ((curveFamily S).mem p.1)).mpr ⟨continuousAt_const,fun _ => Atlas.good_const _⟩
    exact hp.pair (Atlas.identity Atlas.line _)
  have ht : s r ∈ a.target := a.map_source hx
  let g := a.symm ∘ s
  have hg : Atlas.line.RegularAt D.atlas g r := (D.backward ht).comp hs
  have hgx : g r = j x := a.left_inv hx
  have hm : g r ∈ U ∧ D.projection (g r) = (z : ℂ) := by
    have hr : g r ∈ range (M.total z) := ⟨x,hgx.symm⟩
    rw [he] at hr
    exact hr
  have ht' := hs.1.eventually (a.open_target.eventually_mem ht)
  let : Nonempty (F z) := ⟨x⟩
  let b := Function.invFun j ∘ g
  have hb : g =ᶠ[𝓝 r] j ∘ b := by
    filter_upwards [ht',hg.1.eventually (ho.eventually_mem hm.1)] with w hw' hu
    symm
    apply Function.invFun_eq
    change g w ∈ range (M.total z)
    rw [he]
    refine ⟨hu,?_⟩
    change ((D.base ((D.sheet i).symm (s w))).2 : ℂ) = z
    rw [D.base_symm hw']
    have h₀ : ((D.base ((D.sheet i).symm (s r))).2 : ℂ) = z := hm.2
    rw [D.base_symm ht] at h₀
    exact h₀
  have hc : Atlas.line.RegularAt A b r := hj.cancel.mp (hg.congr hb)
  have hr : b r = x := hj.embedding.injective (hb.eq_of_nhds.symm.trans hgx)
  let c := k.coord x
  have he' : b r ∈ c.source := by rw [hr]; exact k.mem x
  have hd : AnalyticAt ℂ (c ∘ b) r := by
    have hcoord := (Atlas.regularAt_iff (k.admitted x) he').mp hc
    exact (analyticAt_pi_iff (f := fun u w => c (b w) u)).mpr
      (fun u => Atlas.line_good.mp (hcoord.2 u))
  let f := fun y => (a (j y)).2
  have hf : A.Good f x := Atlas.line_iff.mp
    ((Atlas.snd (curveFamily S) Atlas.line _).comp ((D.forward hx).comp (hw x)))
  have hdf : DifferentiableAt ℂ (f ∘ c.symm) ((c ∘ b) r) := by
    rw [Function.comp_apply,hr]
    exact (show AnalyticAt ℂ (f ∘ c.symm) (c x) from
      (Atlas.good_iff (k.admitted x) (k.mem x)).mp hf).differentiableAt
  have eq : (f ∘ c.symm) ∘ (c ∘ b) =ᶠ[𝓝 r] id := by
    filter_upwards [hc.1.eventually (c.open_source.eventually_mem he'),ht',hb] with w h h' h''
    simp only [Function.comp_apply,c.left_inv h]
    change (a ((j ∘ b) w)).2 = w
    rw [← h'']
    exact congrArg Prod.snd (a.right_inv h')
  intro _ hn
  have hq := eq.fderiv_eq (𝕜 := ℂ)
  change fderiv ℂ (f ∘ c.symm) (c x) = 0 at hn
  rw [fderiv_comp _ hdf hd.differentiableAt,Function.comp_apply,hr,hn,
    ContinuousLinearMap.zero_comp,fderiv_id] at hq
  exact zero_ne_one (congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hq)

/-- Restrict the sheets and their three possible changes of coordinate
to the fiber, then apply the given polynomial correction. -/
private theorem fiber_order [T2Space X] (ho : IsOpen U)
    (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    (hw : A.Regular D.atlas (M.total z)) (hi : Immersive k D.pure (M.total z))
    {m : ℕ} {L R : Polynomial ℂ} (hL : L.eval 0 = 1)
    (hR : ∀ w : ℂ, holonomy z w * L.eval (holonomy z w) =
      (z : ℂ) * (w * L.eval w) + w^(m+2) * R.eval w) :
    VersionSeven.intrinsicOrder k (T.curve z) (m+1) := by
  let : T2Space K := M.embedding.t2Space
  let : ∀ t, T2Space (F t) := fun t => (T.embedding t).t2Space
  let := k.charted
  let j := M.total z
  let p := D.base ∘ j
  have hp : Continuous p := D.regular_base.continuous.comp hw.continuous
  have hz (y : F z) : ((p y).2 : ℂ) = z := by
    have hr : j y ∈ range (M.total z) := mem_range_self y
    rw [he] at hr
    exact hr.2
  have hzero (q : T.curve z) : D.zero (p q.val) = j q.val := by
    obtain ⟨u,hu⟩ : j q.val ∈ range D.zero := (M.zero _).mpr q.property
    change D.zero (D.base (j q.val)) = j q.val
    rw [← hu,D.base_zero]
  let V (i : X) := j ⁻¹' (D.sheet i).source ∩
    (fun x => (p x,(0 : ℂ))) ⁻¹' (D.sheet i).target
  let f (i : X) (x : F z) := (D.sheet i (j x)).2
  have hv (i : X) : IsOpen (V i) :=
    ((D.sheet i).open_source.preimage hw.continuous).inter
      ((D.sheet i).open_target.preimage (hp.prodMk continuous_const))
  have hf (i : X) : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ (f i) (V i) := by
    intro x hx
    have hg : A.Good (f i) x := Atlas.line_iff.mp
      ((Atlas.snd (curveFamily S) Atlas.line _).comp ((D.forward hx.1).comp (hw x)))
    have ha := (Atlas.good_iff (k.admitted x) (k.mem x)).mp hg
    exact (contMDiffAt_iff.mpr ⟨hg.continuousAt,ha.contDiffAt.contDiffWithinAt⟩).contMDiffWithinAt
  have hl (i : X) (x : F z) (hx : x ∈ V i) : x ∈ T.curve z ↔ f i x = 0 := by
    have ht : (p x,0) ∈ (D.sheet i).target := hx.2
    constructor
    · intro hy
      have hg : D.zero (p x) = j x := hzero ⟨x,hy⟩
      rw [D.zero_eq ht] at hg
      unfold f
      rw [← hg,(D.sheet i).right_inv ht]
    · intro hy
      have hg : (p x,0) = D.sheet i (j x) := Prod.ext (D.base_eq hx.1) hy.symm
      apply (M.zero _).mp
      refine ⟨p x,?_⟩
      rw [D.zero_eq ht,hg]
      exact (D.sheet i).left_inv hx.1
  let a (i : X) : Transverse (T.curve z) :=
    ⟨V i,hv i,f i,hf i,hl i,fun x hx _ => D.fiber_regular M ho he hw hi i x hx.1⟩
  have hcov (q : T.curve z) : ∃ i, q.val ∈ V i := by
    obtain ⟨i,ht⟩ := D.zero_cover (p q.val)
    refine ⟨i,?_,ht⟩
    change j q.val ∈ (D.sheet i).source
    rw [← hzero q,D.zero_eq ht]
    exact (D.sheet i).map_target ht
  choose d hd using hcov
  refine order_of_crossings k (T.square z).geometry.1 hL hR (a ∘ d) hd ?_
  intro u v q hu hv'
  let i := d u
  let l := d v
  have hm : j q.val ∈ (D.sheet i).source ∩ (D.sheet l).source := ⟨hu.1,hv'.1⟩
  have hc : ContinuousAt ((D.sheet i) ∘ j) q.val :=
    ((D.sheet i).continuousAt hm.1).comp hw.continuous.continuousAt
  have hnear : ∀ᶠ x in 𝓝 q.val, j x ∈ (D.sheet i).source :=
    hw.continuous.continuousAt.eventually ((D.sheet i).open_source.eventually_mem hm.1)
  have heq (x : F z) (hx : j x ∈ (D.sheet i).source) :
      ((D.sheet i (j x)).1.2 : ℂ) = z := by
    rw [← D.base_eq hx]
    exact hz x
  change crossing z (f i) (f l) q.val
  rcases D.normal i l _ hm with he'|he'|he'
  · left
    filter_upwards [hnear,hc.eventually he'] with x hx hx'
    simp only [Function.comp_apply,(D.sheet i).left_inv hx] at hx'
    exact hx'
  · right; left
    filter_upwards [hnear,hc.eventually he'] with x hx hx'
    simp only [Function.comp_apply,(D.sheet i).left_inv hx,heq x hx] at hx'
    exact hx'
  · right; right
    filter_upwards [hnear,hc.eventually he'] with x hx hx'
    simp only [Function.comp_apply,(D.sheet i).left_inv hx,heq x hx] at hx'
    exact hx'

/-- The uncorrected equations already have order one on every fiber,
since the multiplier of the holonomy has norm one. -/
theorem first_order [T2Space X] (ho : IsOpen U)
    (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    (hw : A.Regular D.atlas (M.total z)) (hi : Immersive k D.pure (M.total z)) :
    VersionSeven.intrinsicOrder k (T.curve z) 1 := by
  exact D.fiber_order M ho he hw hi (m := 0) (L := 1) (R := 1)
    (by simp) (fun w => by simp [holonomy])

/-- On a fiber whose normal bundle is non-torsion, the suspension
admits defining systems of arbitrarily large order. -/
theorem infinite_type [T2Space X] (ho : IsOpen U)
    (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    (hw : A.Regular D.atlas (M.total z)) (hi : Immersive k D.pure (M.total z))
    (hn : ¬ TorsionNormal z) : VersionSeven.intrinsicType k (T.curve z) = ⊤ := by
  apply top_unique
  apply ENat.forall_natCast_le_iff_le.mp
  intro m _
  obtain ⟨L,R,hL,hR⟩ := correction z (mt (torsionNormal_iff z).mpr hn) m
  have horder := D.fiber_order M ho he hw hi hL hR
  unfold VersionSeven.intrinsicType
  exact le_iSup_of_le m (le_iSup_of_le horder le_self_add)

end SuspensionCharts

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    [T2Space X] [SigmaCompactSpace X]
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- The non-torsion case is now proved from the suspension charts.
The torsion case, the tube and potential inputs and the cited
Koike–Ogawa results remain. -/
theorem theorem_1_2_of_orders (D : SuspensionCharts X S)
    (M : TubeMap T (range D.zero)) (U : Set X) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)}) :
    ∃ W : ∀ z, Atlas (F z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular D.atlas (M.total z)) ∧
    (∀ z, Immersive (k z) D.pure (M.total z)) ∧
    (∀ z, SquareRetraction (W z) (T.curve z)) ∧
    letI := D.pure.charted
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    let flat := fun z => FlatNeighborhood (T.curve z)
    let pshOn := fun z => pshRestriction (k z)
    let finiteType := fun z => VersionSeven.intrinsicType (k z) (T.curve z) ≠ ⊤
    (∀ z, SquareRetraction (W z) (T.curve z) → holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z) →
    (∀ z, finiteType z → LocalLineTube (T.curve z)) →
    (∀ z, finiteType z → UedaExpressions (T.curve z)) →
    (∀ z, SquareRetraction (W z) (T.curve z) → ClassGamma finiteType flat z → ¬ Linearizable z) →
    (∀ z, ¬ RootParameter z → ¬ Linearizable z →
      ∀ V : Set (F z), IsOpen V → T.curve z ⊆ V →
      ∀ Φ : F z → WithTop ℝ, ContinuousOn Φ V → pshOn z (V \ T.curve z) Φ →
      ∀ y ∈ T.curve z, Φ y ≠ ⊤) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      ClassGamma finiteType flat z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)} := by
  obtain ⟨W,k,hw,hi,hret,h⟩ := theorem_1_2_of_suspension D M U ho he
  refine ⟨W,k,hw,hi,hret,?_⟩
  intro flat pshOn finiteType hfinite ht hu hiii hko
  refine h hfinite ht hu ?_ hiii hko
  intro z hz hfin
  exact hfin (D.infinite_type M ho (he z) (hw z) (hi z) hz)

end DivisorNeighborhoods.Gamma
