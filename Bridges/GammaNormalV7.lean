module

public import Bridges.GammaStabilityV7

/-!
# Normal levels of Ueda's potential, v7 Lemma 3.1
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent
open Kahler Exterior Coefficients Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]

/-- A single inverse range works on the compact unit circle bundle.
Strict monotonicity and compactness also give joint continuity at radius zero. -/
private theorem inverse_radii [Nonempty S] {R : ℝ} (hR : 0 < R) (g : ℝ → S → ℝ)
    (hg : ContinuousOn (fun q : ℝ × S => g q.1 q.2) (Icc 0 R ×ˢ univ))
    (h0 : ∀ u, g 0 u = 0) (hd : ∀ t ∈ Ioo 0 R, ∀ u, 0 < deriv (fun s => g s u) t) :
    ∃ a : ℝ, 0 < a ∧ ∃ q : ℝ → S → ℝ,
      (∀ u, q 0 u = 0) ∧
      (∀ y ∈ Ioo 0 a, ∀ u, q y u ∈ Ioo 0 R) ∧
      (∀ y ∈ Ico 0 a, ∀ u, g (q y u) u = y) ∧
      (∀ t ∈ Ioo 0 R, ∀ u, g t u < a → 0 < g t u ∧ q (g t u) u = t) ∧
      ContinuousOn (fun p : ℝ × S => q p.1 p.2) (Ico 0 a ×ˢ univ) ∧
      ∀ y ∈ Ioo 0 a, ∀ u, DifferentiableAt ℝ (fun s => q s u) y := by
  have hc (u : S) : ContinuousOn (fun t => g t u) (Icc 0 R) :=
    hg.comp' (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,trivial⟩)
  have hm (u : S) : StrictMonoOn (fun t => g t u) (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc u)
    rw [interior_Icc]
    exact fun t ht => hd t ht u
  have hR' : Continuous (g R) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨⟨hR.le,le_rfl⟩,trivial⟩
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn univ_nonempty hR'.continuousOn
  let a := g R v
  have hap : 0 < a := (h0 v).symm ▸ hm v (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR
  have hsol (y : ℝ) (hy : y ∈ Ico 0 a) (u : S) :
      ∃ t ∈ Icc 0 R, g t u = y :=
    intermediate_value_Icc hR.le (hc u)
      ⟨(h0 u).trans_le hy.1, hy.2.le.trans (hv (mem_univ u))⟩
  let q (y : ℝ) (u : S) := if hy : y ∈ Ico 0 a then (hsol y hy u).choose else 0
  have hq (y : ℝ) (hy : y ∈ Ico 0 a) (u : S) : q y u ∈ Icc 0 R ∧ g (q y u) u = y := by
    rw [show q y u = _ from dite_eq_left hy]
    exact (hsol y hy u).choose_spec
  have hq' (y : ℝ) (hy : y ∈ Ioo 0 a) (u : S) : q y u ∈ Ioo 0 R := by
    obtain ⟨ht,he⟩ := hq y ⟨hy.1.le,hy.2⟩ u
    constructor
    · exact ht.1.lt_of_ne fun h => hy.1.ne ((h0 u).symm.trans (by rw [h]; exact he))
    · exact ht.2.lt_of_ne fun h => (hy.2.trans_le (hv (mem_univ u))).ne
        (he.symm.trans (congrArg (fun t => g t u) h))
  have hcq : ContinuousOn (fun p : ℝ × S => q p.1 p.2) (Ico 0 a ×ˢ univ) := by
    let T : Set (ℝ × S) := Icc 0 R ×ˢ univ
    let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
    let f : T → ℝ × S := fun p => (g p.val.1 p.val.2, p.val.2)
    have hf : Continuous f := hg.domRestrict.prodMk continuous_subtypeVal.snd
    have hinj : Function.Injective f := by
      rintro ⟨⟨t,u⟩,ht⟩ ⟨⟨s,w⟩,hs⟩ he
      change (g t u,u) = (g s w,w) at he
      obtain ⟨he,rfl⟩ := Prod.mk.inj he
      exact Subtype.ext (Prod.ext ((hm u).injOn ht.1 hs.1 he) rfl)
    let B : Set (ℝ × S) := Ico 0 a ×ˢ univ
    let inv : B → T := fun p => ⟨(q p.val.1 p.val.2,p.val.2), (hq _ p.property.1 _).1,trivial⟩
    have hi : Continuous inv := by
      apply (hf.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
      have he : f ∘ inv = (Subtype.val : B → ℝ × S) := by
        funext p
        exact Prod.ext (hq _ p.property.1 _).2 rfl
      rw [he]
      exact continuous_subtypeVal
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hi).fst
  refine ⟨a,hap,q,?_,hq',fun y hy u => (hq y hy u).2,?_,hcq,?_⟩
  · intro u
    obtain ⟨h,e⟩ := hq 0 ⟨le_rfl,hap⟩ u
    exact (hm u).injOn h (left_mem_Icc.mpr hR.le) (e.trans (h0 u).symm)
  · intro t ht u hy
    have ht' : t ∈ Icc 0 R := ⟨ht.1.le,ht.2.le⟩
    have hp := (h0 u).symm.trans_lt (hm u (left_mem_Icc.mpr hR.le) ht' ht.1)
    obtain ⟨h,e⟩ := hq (g t u) ⟨hp.le,hy⟩ u
    exact ⟨hp,(hm u).injOn h ht' e⟩
  · intro y hy u
    have hqC : ContinuousOn (fun t => q t u) (Ioo 0 a) :=
      hcq.comp' (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨⟨h.1.le,h.2⟩,trivial⟩)
    have hp := hd _ (hq' y hy u) u
    have hh := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
    exact (HasDerivAt.of_local_left_inverse (hqC.continuousAt (isOpen_Ioo.mem_nhds hy))
      hh hp.ne' ((isOpen_Ioo.eventually_mem hy).mono fun t ht =>
        (hq t ⟨ht.1.le,ht.2⟩ u).2)).differentiableAt


private theorem second_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  have hd := (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact hd.clm_apply (differentiableAt_const (1 : ℝ))

/-- The positive normal quadratic term at the zero section. -/
theorem normal_quadratic {f b : ℝ → ℝ} {w : ℝ → ℂ} (hw : ContDiffAt ℝ 2 w 0)
    (hw0 : w 0 = 0) (ht : deriv w 0 ≠ 0) (hb : ContDiffAt ℝ 2 b 0)
    (hp : 0 < b 0) (he : f =ᶠ[𝓝 0] fun t => ‖w t‖ ^ 2 * b t) :
    deriv f 0 = 0 ∧ 0 < deriv (deriv f) 0 := by
  let g := fun t => 2 * inner ℝ (w t) (deriv w t) * b t + ‖w t‖ ^ 2 * deriv b t
  have hd : deriv f =ᶠ[𝓝 0] g := by
    refine he.deriv.trans ?_
    filter_upwards [hw.eventually (by simp),hb.eventually (by simp)] with t h₁ h₂
    exact (((h₁.differentiableAt (by simp)).hasDerivAt.norm_sq).mul
      ((h₂.differentiableAt (by simp)).hasDerivAt)).deriv
  have h₁ := (hw.differentiableAt (by simp)).hasDerivAt
  have h₂ := (hb.differentiableAt (by simp)).hasDerivAt
  have h₃ := (second_deriv hw).hasDerivAt
  have h₄ := (second_deriv hb).hasDerivAt
  have hg := ((((h₁.inner ℝ h₃).const_mul (2 : ℝ)).mul h₂).add (h₁.norm_sq.mul h₄)).deriv
  rw [hd.self_of_nhds,hd.deriv_eq]
  change deriv g 0 = _ at hg
  rw [hg]
  have hp' : 0 < ‖deriv w 0‖ := norm_pos_iff.mpr ht
  simp only [g,hw0,inner_zero_left,zero_mul,zero_add,add_zero,mul_zero,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,real_inner_self_eq_norm_sq,true_and]
  positivity


variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X] {Y V : Set X}
    {Φ : X → ℝ} {ℓ : ℕ}

/-- Ordinary tubular coordinates on the unit normal circle bundle.
The signed radial paths are smooth, with continuous second radial
derivatives for smooth scalar tests along the zero section. No radial
formula for the potential or its level sets is part of this datum. -/
structure NormalTube (S : Type) [TopologicalSpace S] (Y V : Set X) where
  radius : ℝ
  positive : 0 < radius
  point : ℝ → S → X
  base : S → Y
  continuous_base : Continuous base
  open_base : IsOpenMap base
  fiber : ∀ b : Y, Circle ≃ₜ (base ⁻¹' {b})
  center : ∀ u, point 0 u = (base u).val
  continuous : ContinuousOn (fun p : ℝ × S => point p.1 p.2) (Ico 0 radius ×ˢ univ)
  open_disk : ∀ r ∈ Ioo 0 radius, IsOpen (Y ∪ {x | ∃ t ∈ Ioo 0 r, ∃ u, point t u = x})
  contains : Y ⊆ V
  lands : ∀ t ∈ Ioo 0 radius, ∀ u, point t u ∈ V \ Y
  smooth : ∀ t ∈ Ico 0 radius, ∀ u,
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,H 2) ∞ (fun s => point s u) t
  variation : ∀ (f : X → ℝ) (u : S), ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ f (point 0 u) →
    ContinuousAt (fun p : ℝ × S =>
      deriv (deriv (fun t => f (point t p.2))) p.1) (0,u)

variable (T : NormalTube S Y V)

/-- The local defining equations and smooth positive factors of lines
912–919. Radial transversality expresses that the rays of the tubular
chart point in nonzero normal directions. -/
def NormalTube.LocalEquations (T : NormalTube S Y V) (Φ : X → ℝ) (ℓ : ℕ) : Prop :=
  ∀ x ∈ V, ∃ (w : X → ℂ) (b : X → ℝ),
    ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ w x ∧ ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ b x ∧
    0 < b x ∧ (x ∈ Y → b x = 1) ∧
    (∀ u, T.point 0 u = x → deriv (fun t => w (T.point t u)) 0 ≠ 0) ∧
    ∀ᶠ y in 𝓝 x, (w y = 0 ↔ y ∈ Y) ∧ 0 < b y ∧
      (y ∉ Y → Φ y = (‖w y‖ ^ (2 * ℓ))⁻¹ * b y)

/-- Extend the inverse power by zero along the divisor. -/
def inversePotential (Y : Set X) (Φ : X → ℝ) (ℓ : ℕ) (x : X) : ℝ := by
  classical
  exact if x ∈ Y then 0 else Φ x ^ (-(ℓ : ℝ)⁻¹)


namespace NormalTube
variable (hℓ : 0 < ℓ) (he : T.LocalEquations Φ ℓ)
include hℓ he

omit [CompactSpace S] [T2Space S] in
private theorem expansion (x : X) (hx : x ∈ V) :
    ∃ (w : X → ℂ) (b : X → ℝ),
      ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ,ℂ) ∞ w x ∧
      ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (fun y => b y ^ (-(ℓ : ℝ)⁻¹)) x ∧
      0 < b x ∧ (x ∈ Y → w x = 0) ∧
      (∀ u, T.point 0 u = x → deriv (fun t => w (T.point t u)) 0 ≠ 0) ∧
      (x ∉ Y → Φ x = (‖w x‖ ^ (2 * ℓ))⁻¹ * b x) ∧
      inversePotential Y Φ ℓ =ᶠ[𝓝 x] fun y => ‖w y‖ ^ 2 * b y ^ (-(ℓ : ℝ)⁻¹) := by
  obtain ⟨w,b,hw,hb,hp,_,ht,h⟩ := he x hx
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (-(ℓ : ℝ)⁻¹)) (b x) :=
    contDiffAt_id.rpow contDiffAt_const hp.ne'
  refine ⟨w,b,Patching.real_smooth hw,hs.contMDiffAt.comp x hb,hp,
    h.self_of_nhds.1.mpr,ht,h.self_of_nhds.2.2,?_⟩
  filter_upwards [h] with y hy
  by_cases hY : y ∈ Y
  · simp [inversePotential,hY,hy.1.mpr hY]
  simp only [inversePotential,ite_eq_right hY,hy.2.2 hY]
  rw [Real.mul_rpow (by positivity) hy.2.1.le,Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity),inv_inv,pow_mul, Real.pow_rpow_inv_natCast (by positivity) hℓ.ne']

omit [CompactSpace S] [T2Space S] in
/-- Smooth extension across the curve of Φ^(-1/ℓ). -/
theorem smooth_extension {x : X} (hx : x ∈ V) :
    ContMDiffAt 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ (inversePotential Y Φ ℓ) x := by
  obtain ⟨w,b,hw,hb,_,_,_,_,h⟩ := T.expansion hℓ he x hx
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) (w x) := contDiffAt_id.norm_sq ℂ
  exact ((hn.contMDiffAt.comp x hw).mul hb).congr_of_eventuallyEq h


omit [T2Space S] in
/-- Positivity of the second derivative at the zero section yields
strict radial increase on one common tube over the curve. -/
theorem increasing :
    ∃ R ∈ Ioo 0 T.radius, ∀ t ∈ Ioo 0 R, ∀ u,
      0 < deriv (fun s => inversePotential Y Φ ℓ (T.point s u)) t := by
  let f := inversePotential Y Φ ℓ
  let g := fun u t => f (T.point t u)
  have hY (u : S) : T.point 0 u ∈ Y := (T.center u).symm ▸ (T.base u).property
  have h0 (u : S) : deriv (g u) 0 = 0 ∧ 0 < deriv (deriv (g u)) 0 := by
    obtain ⟨w,b,hw,hb,hp,hw0,ht,_,h⟩ := T.expansion hℓ he _ (T.contains (hY u))
    have hs := T.smooth 0 ⟨le_rfl,T.positive⟩ u
    have hw' : ContDiffAt ℝ 2 (fun t => w (T.point t u)) 0 :=
      (hw.comp 0 hs).contDiffAt.of_le (by simp)
    have hb' : ContDiffAt ℝ 2 (fun t => b (T.point t u) ^ (-(ℓ : ℝ)⁻¹)) 0 :=
      (hb.comp 0 hs).contDiffAt.of_le (by simp)
    exact normal_quadratic hw' (hw0 (hY u)) (ht u rfl) hb'
      (Real.rpow_pos_of_pos hp _) (h.comp_tendsto hs.continuousAt.tendsto)
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set S), 0 < deriv (deriv (g u)) t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    exact (T.variation f u (T.smooth_extension hℓ he (T.contains (hY u)))).eventually
      (lt_mem_nhds (h0 u).2)
  obtain ⟨ε,hε,hq⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨R,hR,hR'⟩ := exists_between (lt_min T.positive hε)
  obtain ⟨hR₁,hR₂⟩ := lt_min_iff.mp hR'
  refine ⟨R,⟨hR,hR₁⟩,?_⟩
  intro t ht u
  have hmono : StrictMonoOn (deriv (g u)) (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro s hs
      have hV : T.point s u ∈ V := by
        rcases eq_or_lt_of_le hs.1 with rfl|hp
        · exact T.contains (hY u)
        exact (T.lands s ⟨hp,hs.2.trans_lt hR₁⟩ u).1
      exact (second_deriv (((T.smooth_extension hℓ he hV).comp s
        (T.smooth s ⟨hs.1,hs.2.trans_lt hR₁⟩ u)).contDiffAt.of_le (by simp))).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro s hs
      apply hq _ u trivial
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs.1]
      exact hs.2.trans hR₂
  exact (h0 u).1.symm.trans_lt (hmono (left_mem_Icc.mpr hR.le) ⟨ht.1.le,ht.2.le⟩ ht.1)


/-- After shrinking the tube, use the radius r = √ψ. The map from
the old radius is strictly increasing, giving a continuous inverse
even at zero, differentiable on the punctured rays. -/
theorem normalized [Nonempty S] :
    ∃ W ⊆ V, ∃ P : UedaChart S Y W Φ (inversePotential Y Φ ℓ) ℓ, P.RadialSmooth := by
  obtain ⟨R,hR,hd⟩ := T.increasing hℓ he
  let f := inversePotential Y Φ ℓ
  have hz (y : X) (hy : y ∈ Y) : f y = 0 := by simp [f,inversePotential,hy]
  have hY (u : S) : T.point 0 u ∈ Y := (T.center u).symm ▸ (T.base u).property
  have hV (s : ℝ) (hs : s ∈ Icc 0 R) (u : S) : T.point s u ∈ V := by
    rcases eq_or_lt_of_le hs.1 with rfl|hp
    · exact T.contains (hY u)
    exact (T.lands s ⟨hp,hs.2.trans_lt hR.2⟩ u).1
  have hfc : ContinuousOn f V := fun _ hx =>
    (T.smooth_extension hℓ he hx).continuousAt.continuousWithinAt
  let g := fun t u => f (T.point t u)
  have hc : ContinuousOn (fun p : ℝ × S => g p.1 p.2) (Icc 0 R ×ˢ univ) :=
    hfc.comp' (T.continuous.mono (fun _ h => ⟨⟨h.1.1,h.1.2.trans_lt hR.2⟩,trivial⟩))
      (fun _ h => hV _ h.1 _)
  obtain ⟨a,ha,q,hq₀,hq,hg,hinv,hqc,hqd⟩ :=
    inverse_radii hR.1 g hc (fun u => hz _ (hY u)) hd
  let B := Y ∪ {x | ∃ t ∈ Ioo 0 R, ∃ u, T.point t u = x}
  have hsub : B ⊆ V := by
    rintro x (hy|⟨t,ht,u,rfl⟩)
    · exact T.contains hy
    exact hV t ⟨ht.1.le,ht.2.le⟩ u
  let W := B ∩ f ⁻¹' Iio a
  have hW : W ⊆ V := inter_subset_left.trans hsub
  let p := fun r u => T.point (q (r^2) u) u
  have hr' {r : ℝ} (hr : r ∈ Ioo 0 (Real.sqrt a)) : r^2 ∈ Ioo 0 a :=
    ⟨pow_pos hr.1 _,(Real.lt_sqrt hr.1.le).mp hr.2⟩
  have hp {r : ℝ} (hr : r ∈ Ioo 0 (Real.sqrt a)) (u : S) :
      f (p r u) = r ^ 2 := hg _ ⟨(hr' hr).1.le,(hr' hr).2⟩ u
  have hsqr : MapsTo (fun p : ℝ × S => (p.1 ^ 2,p.2))
      (Ico 0 (Real.sqrt a) ×ˢ univ) (Ico 0 a ×ˢ univ) :=
    fun x hx => ⟨⟨sq_nonneg _,(Real.lt_sqrt hx.1.1).mp hx.1.2⟩,trivial⟩
  let P : UedaChart S Y W Φ f ℓ := {
    radius := Real.sqrt a
    positive := Real.sqrt_pos_of_pos ha
    point := p
    lands := by
      intro r hr u
      have ht := hq _ (hr' hr) u
      refine ⟨⟨Or.inr ⟨_,ht,u,rfl⟩,?_⟩, (T.lands _ ⟨ht.1,ht.2.trans hR.2⟩ u).2⟩
      exact (hp hr u).trans_lt (hr' hr).2
    covers := by
      rintro x ⟨⟨hB,hf⟩,hY'⟩
      obtain ⟨t,ht,u,rfl⟩ := Or.resolve_left hB hY'
      obtain ⟨hgt,hin⟩ := hinv t ht u hf
      refine ⟨Real.sqrt (g t u),⟨Real.sqrt_pos_of_pos hgt,Real.sqrt_lt_sqrt hgt.le hf⟩,u,?_⟩
      simp only [p,Real.sq_sqrt hgt.le,hin]
    local_equations := by
      intro x hx
      obtain ⟨w,b,_,_,hb,_,_,hφ,hψ⟩ := T.expansion hℓ he x (hW hx.1)
      exact ⟨w x,b x,hb,hφ hx.2,hψ.self_of_nhds⟩
    openSet := (hfc.mono hsub).isOpen_inter_preimage (T.open_disk _ hR) isOpen_Iio
    contains := fun y hy => ⟨Or.inl hy,(hz y hy).trans_lt ha⟩
    base := T.base
    continuous_base := T.continuous_base
    open_base := T.open_base
    fiber := T.fiber
    center := fun u => by simp [p,hq₀,T.center]
    continuous := by
      have hc' := hqc.comp' ((continuous_fst.pow 2).prodMk continuous_snd).continuousOn hsqr
      apply T.continuous.comp' (hc'.prodMk continuous_snd.continuousOn)
      intro z hz
      change (q (z.1 ^ 2) z.2,z.2) ∈ Ico 0 T.radius ×ˢ univ
      rcases eq_or_lt_of_le hz.1.1 with h|h
      · simp only [← h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,hq₀]
        exact ⟨⟨le_rfl,T.positive⟩,trivial⟩
      · have ht := hq _ (hr' ⟨h,hz.1.2⟩) z.2
        exact ⟨⟨ht.1.le,ht.2.trans hR.2⟩,trivial⟩
    extension := hfc.mono hW
    zero := hz
    squared := fun _ hr => hp hr }
  refine ⟨W,hW,P,?_⟩
  intro r hr u
  have ht := hq _ (hr' hr) u
  have hs := T.smooth _ ⟨ht.1.le,ht.2.trans hR.2⟩ u
  have hd' : ContDiffAt ℝ ∞ (fun t => chartAt (H 2) (p r u) (T.point t u)) (q (r^2) u) := by
    rw [contMDiffAt_iff] at hs
    have hc' := hs.2
    simp only [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
      contDiffWithinAt_univ] at hc'
    exact hc'
  have hsq : DifferentiableAt ℝ (fun s => s ^ 2) r := (hasDerivAt_pow 2 r).differentiableAt
  have hi : DifferentiableAt ℝ (fun s => q (s ^ 2) u) r :=
    DifferentiableAt.comp (f := fun t => t^2) r (hqd _ (hr' hr) u) hsq
  exact DifferentiableAt.comp (f := fun s => q (s^2) u)
    (g := fun t => chartAt (H 2) (p r u) (T.point t u))
    r (hd'.differentiableAt (by simp)) hi

end NormalTube

/-- The finite-type data before applying the radial normalization in
Lemma 3.1. The tubular coordinates may be independent of the potential. -/
def TubularPotential (ρ : X → ℝ) : Prop :=
  IsConnected {x | ρ x = 0} ∧ ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S)
    (_ : T2Space S) (V : Set X) (Φ : X → ℝ) (ℓ : ℕ)
    (T : NormalTube S {x | ρ x = 0} V), 0 < ℓ ∧ T.LocalEquations Φ ℓ ∧
    (∀ x ∈ V \ {x | ρ x = 0}, SmoothAt (H 2) Φ x) ∧
    ∀ x ∈ V \ {x | ρ x = 0}, ∀ v ≠ 0, 0 < thetaEntry (levi (H 2) Φ x) v

theorem TubularPotential.strictPotential {ρ : X → ℝ} (h : TubularPotential ρ) :
    StrictPotential ρ := by
  obtain ⟨hY,S,t,k,s,V,Φ,ℓ,T,hℓ,he,hs,hp⟩ := h
  obtain ⟨y,hy⟩ := hY.nonempty
  let : Nonempty S := ⟨(T.fiber ⟨y,hy⟩ 1).val⟩
  obtain ⟨W,hW,P,hP⟩ := T.normalized hℓ he
  exact ⟨hY,S,t,k,W,Φ,_,ℓ,P,hℓ,hP,fun x hx => hs x ⟨hW hx.1,hx.2⟩,
    fun x hx => hp x ⟨hW hx.1,hx.2⟩⟩

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    [∀ z, ChartedSpace (H 2) (F z)]

/-- Theorem 1.2 with the normalized radius and the radial differentiability
of the new coordinates derived from the ordinary tubular chart. -/
theorem theorem_1_2_of_tubular_potential [∀ z, T2Space (F z)]
    (ρ : ∀ z, F z → ℝ) (finiteType flat : Circle → Prop)
    (pshOn : ∀ z, Set (F z) → (F z → WithTop ℝ) → Prop)
    (hc : ∀ z, Continuous (ρ z)) (hn : ∀ z x, 0 ≤ ρ z x)
    (hk : ∀ z, IsCompact {x | ρ z x ≤ 1})
    (ht : SmoothFiberCharts ρ)
    (hFinite : ∀ z, holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z)
    (hUeda : ∀ z, finiteType z → TubularPotential (ρ z))
    (hInfinite : ∀ z, ¬ RootParameter z → ¬ finiteType z)
    (hFlat : ∀ z, flat z → ∃ V : Set (F z), IsOpen V ∧ {x | ρ z x = 0} ⊆ V ∧
      ∀ U, Candidate (ρ z) StrongBoundary U → ¬ closure U ⊆ V)
    (hKOiii : ∀ z, ClassGamma finiteType flat z → ¬ RootParameter z ∧ ¬ Linearizable z)
    (hKO : ∀ z, ¬ RootParameter z → ¬ Linearizable z → BoundedPSH (ρ z) (pshOn z)) :
    Dense {z : Circle | ¬ RootParameter z ∧ ClassGamma finiteType flat z ∧
      HasBasis (ρ z) StrongBoundary ∧ BoundedPSH (ρ z) (pshOn z)} := by
  exact theorem_1_2_of_smooth_motion ρ finiteType flat pshOn hc hn hk ht hFinite
    (fun z hz => (hUeda z hz).strictPotential) hInfinite hFlat hKOiii hKO

end DivisorNeighborhoods.Gamma
