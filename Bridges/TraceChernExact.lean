module

public import Bridges.TraceSmoothFlat

/-!
# Vanishing of the curvature pairing near a smoothly flat divisor line

In a smooth flat frame the local connection form is dᶜ of the metric
weight in a holomorphic frame, minus d of the argument of the change of
frame divided by 2π. These expressions agree on overlaps by the
Cauchy–Riemann equations. Only a neighborhood of the support is used.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5600

local notation "Box" => ANNS.BoxFormStokes.Model

namespace SmoothFlatNear

variable {n : ℕ} {X J : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {U : J → Set X} {L : Flat.LineCocycle (E := H n) U} {Y : Set X}
    (s : SmoothFlatNear L Y) (g : Reference L)

private theorem analytic_of_exp {F : H n → ℂ} {z : H n}
    (hf : ContinuousAt F z) (he : AnalyticAt ℂ (fun w => Complex.exp (F w)) z) :
    AnalyticAt ℂ F z := by
  let u := fun w => Complex.exp (F w) / Complex.exp (F z)
  have hu : AnalyticAt ℂ u z := he.div analyticAt_const (Complex.exp_ne_zero _)
  have hs : u z ∈ Complex.slitPlane := by
    simpa only [u,div_self (Complex.exp_ne_zero _)] using Complex.one_mem_slitPlane
  have hi : ContinuousAt (fun w => (F w - F z).im) z :=
    Complex.continuous_im.continuousAt.comp (hf.sub continuousAt_const)
  have h₀ : (F z - F z).im ∈ Ioo (-Real.pi) Real.pi := by
    simp [Real.pi_pos]
  apply (((analyticAt_clog hs).comp hu).add (analyticAt_const (v := F z))).congr
  filter_upwards [hi.eventually (isOpen_Ioo.mem_nhds h₀)] with w hw
  change Complex.log (Complex.exp (F w) / Complex.exp (F z)) + F z = F w
  rw [← Complex.exp_sub,Complex.log_exp hw.1 hw.2.le,sub_add_cancel]

private theorem cr_identity {F : H n → ℂ} {z : H n} (hf : AnalyticAt ℂ F z)
    {u v u' v' : H n → ℝ} {c : ℝ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (hu' : DifferentiableAt ℝ u' z) (hv' : DifferentiableAt ℝ v' z)
    (hr : ∀ᶠ w in 𝓝 z, u w - u' w = 2 * (F w).re + c)
    (hi : ∀ᶠ w in 𝓝 z, v w - v' w = (2 * Real.pi)⁻¹ * (F w).im) :
    conjugateDiff (fderiv ℝ u z) - conjugateDiff (fderiv ℝ u' z) =
      first (fderiv ℝ v z) - first (fderiv ℝ v' z) := by
  have hd := hf.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h₁ := ((Complex.reCLM.hasFDerivAt.comp z hd).const_mul 2).add_const c
  have h₂ := (Complex.imCLM.hasFDerivAt.comp z hd).const_mul (2 * Real.pi)⁻¹
  have h₃ := (hu.hasFDerivAt.sub hu'.hasFDerivAt).unique (h₁.congr_of_eventuallyEq hr)
  have h₄ := (hv.hasFDerivAt.sub hv'.hasFDerivAt).unique (h₂.congr_of_eventuallyEq hi)
  rw [← map_sub,h₃]
  apply ContinuousAlternatingMap.ext
  intro a
  have ha : a = ![a 0] := by funext i; fin_cases i; rfl
  rw [ha,conjugateDiff_apply,ContinuousAlternatingMap.sub_apply]
  change ((-(2 * (fderiv ℂ F z (Complex.I • a 0)).re) / (4 * Real.pi) : ℝ) : ℂ) =
    (fderiv ℝ v z (a 0) : ℂ) - (fderiv ℝ v' z (a 0) : ℂ)
  rw [← Complex.ofReal_sub,← sub_apply,h₄,map_smul,smul_eq_mul,
    Complex.mul_re,Complex.I_re,Complex.I_im]
  congr 1
  change -(2 * (0 * _ - 1 * (fderiv ℂ F z (a 0)).im)) / (4 * Real.pi) =
    (2 * Real.pi)⁻¹ * (fderiv ℂ F z (a 0)).im
  ring

private structure Patch where
  i : s.I
  W : Set X
  opened : IsOpen W
  sub : W ⊆ s.V i
  F : X → ℂ
  cont : ContinuousOn F W
  log : ∀ x ∈ W, Complex.exp (F x) = s.a i x
  u : X → ℝ
  v : X → ℝ
  hu : Regular (H n) (id : X → X) u
  hv : Regular (H n) (id : X → X) v
  weight : ∀ x ∈ W, u x = g.frameWeight (s.p i) x
  argument : ∀ x ∈ W, v x = (2 * Real.pi)⁻¹ * (F x).im

private theorem overlap (P Q : Patch s g) {x : X} (hx : x ∈ P.W) (hy : x ∈ Q.W) :
    conjugateDiff (Kahler.diff (H n) P.u x) - conjugateDiff (Kahler.diff (H n) Q.u x) =
      first (Kahler.diff (H n) P.v x) - first (Kahler.diff (H n) Q.v x) := by
  let e := chartAt (H n) x
  let F := fun z => P.F (e.symm z) - Q.F (e.symm z)
  let G := L.g (s.p P.i) (s.p Q.i)
  have hp := s.sub P.i (P.sub hx)
  have hq := s.sub Q.i (Q.sub hy)
  have hu := ((L.isOpen (s.p P.i)).inter (L.isOpen (s.p Q.i))).mem_nhds
    (show x ∈ U (s.p P.i) ∩ U (s.p Q.i) from ⟨hp,hq⟩)
  have ha : AnalyticAt ℂ (G ∘ e.symm) (e x) :=
    Coordinates.analytic_pull ((L.hol _ _).contMDiffAt hu)
  obtain ⟨c,hc⟩ := s.constant _ _ x (P.sub hx) (Q.sub hy)
  have hc₀ : c ≠ 0 := by
    rw [← hc.self_of_nhds]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (s.ne _ _ (P.sub hx)))
      (L.ne _ _ _ ⟨hp,hq⟩)) (s.ne _ _ (Q.sub hy))
  have hw := P.opened.mem_nhds hx
  have hw' := Q.opened.mem_nhds hy
  have he : ∀ᶠ y in 𝓝 x, G y = Complex.exp (P.F y - Q.F y) * c := by
    filter_upwards [hw,hw',hc] with y hy₁ hy₂ hy₃
    rw [Complex.exp_sub,P.log _ hy₁,Q.log _ hy₂,← hy₃]
    have h₁ := s.ne _ _ (P.sub hy₁)
    have h₂ := s.ne _ _ (Q.sub hy₂)
    dsimp [G]
    field_simp
  have hf : AnalyticAt ℂ F (e x) := by
    apply analytic_of_exp
    · have h := e.continuousAt_symm (e.map_source (mem_chart_source (H n) x))
      have h' := (P.cont.continuousAt hw).sub (Q.cont.continuousAt hw')
      rw [← e.left_inv (mem_chart_source (H n) x)] at h'
      exact h'.comp h
    · apply (ha.div analyticAt_const hc₀).congr
      filter_upwards [Coordinates.pull_eventually (H n) x he] with z hz
      exact (div_eq_iff hc₀).mpr hz
  refine cr_identity hf (c := 2 * Real.log ‖c‖)
    ((P.hu x).differentiableAt (by simp)) ((P.hv x).differentiableAt (by simp))
    ((Q.hu x).differentiableAt (by simp)) ((Q.hv x).differentiableAt (by simp)) ?_ ?_
  · have hr : ∀ᶠ y in 𝓝 x, P.u y - Q.u y =
        2 * (P.F y - Q.F y).re + 2 * Real.log ‖c‖ := by
      filter_upwards [hw,hw',he] with y hy₁ hy₂ hy₃
      have h₁ := s.sub P.i (P.sub hy₁)
      have h₂ := s.sub Q.i (Q.sub hy₂)
      have h₃ : G y ≠ 0 := L.ne _ _ _ ⟨h₁,h₂⟩
      rw [P.weight _ hy₁,Q.weight _ hy₂,Reference.frameWeight,Reference.frameWeight,
        g.change _ _ y ⟨h₁,h₂⟩,Real.log_mul (g.pos _ _ h₁).ne'
          (pow_ne_zero _ (norm_ne_zero_iff.mpr h₃)), Real.log_pow]
      change -_ - -(Real.log _ + _ * Real.log ‖G y‖) = _
      rw [hy₃,norm_mul,Complex.norm_exp,Real.log_mul (Real.exp_pos _).ne'
        (norm_ne_zero_iff.mpr hc₀),Real.log_exp]
      push_cast
      ring
    exact Coordinates.pull_eventually (H n) x hr
  · have hi : ∀ᶠ y in 𝓝 x, P.v y - Q.v y = (2 * Real.pi)⁻¹ * (P.F y - Q.F y).im := by
      filter_upwards [hw,hw'] with y hy₁ hy₂
      rw [P.argument _ hy₁,Q.argument _ hy₂,Complex.sub_im,mul_sub]
    exact Coordinates.pull_eventually (H n) x hi

variable [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X]

private theorem extend {O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O)
    (f : X → ℝ) (h : ∀ y ∈ O, SmoothAt (H n) f y) :
    ∃ u, Regular (H n) (id : X → X) u ∧ u =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hs,_,hsupp,h₁,_⟩ := Primitive.cutoff_inside (E := H n)
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  refine ⟨fun y => χ y * f y,?_,?_⟩
  · intro y
    by_cases hy : y ∈ O
    · exact (Coordinates.smooth_pull (hs y)).mul (h y hy)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Coordinates.pull_eventually (H n) y
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsupp y) hy))] with z hz
      exact (congrArg (fun a : ℝ => a * f ((chartAt (H n) y).symm z)) hz).trans (zero_mul _)
  · filter_upwards [h₁ x (mem_singleton _)] with y hy
    rw [hy,one_mul]

private theorem patch_at {x : X} (hx : x ∈ Y) : ∃ P : Patch s g, x ∈ P.W := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (s.cover hx)
  let a := s.a i x
  have ha : a ≠ 0 := s.ne _ _ hi
  let t := fun y => s.a i y / a
  let O := s.V i ∩ t ⁻¹' Complex.slitPlane
  let F := fun y => Complex.log (t y) + Complex.log a
  have ht : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ t (s.V i) :=
    by
      intro y hy
      have h : ContDiffAt ℝ ∞ (fun z : ℂ => z / a) (s.a i y) :=
        contDiffAt_id.div_const a
      exact h.contMDiffAt.comp_contMDiffWithinAt y (s.smooth i y hy)
  have ho : IsOpen O := ht.continuousOn.isOpen_inter_preimage (s.opened i)
    Complex.isOpen_slitPlane
  have hxO : x ∈ O := by
    refine ⟨hi,?_⟩
    change a / a ∈ Complex.slitPlane
    rw [div_self ha]
    exact Complex.one_mem_slitPlane
  have hf (y : X) (hy : y ∈ O) : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ F y := by
    have hl : ContDiffAt ℝ ∞ Complex.log (t y) :=
      (Complex.contDiffAt_log hy.2).restrict_scalars ℝ
    exact (hl.contMDiffAt.comp y (ht.contMDiffAt ((s.opened i).mem_nhds hy.1))).add
      contMDiffAt_const
  obtain ⟨u,hu,heu⟩ := extend ho hxO (g.frameWeight (s.p i))
    (fun _ hy => g.frameWeight_smooth (s.sub _ hy.1))
  obtain ⟨v,hv,hev⟩ := extend (n := n) ho hxO (fun y => (2 * Real.pi)⁻¹ * (F y).im)
    (fun y hy => Coordinates.smooth_pull (contMDiffAt_const.mul
      (Complex.imCLM.contDiff.contDiffAt.contMDiffAt.comp y (hf y hy))))
  obtain ⟨W,hW,hw,hm⟩ := mem_nhds_iff.mp ((ho.eventually_mem hxO).and (heu.and hev))
  refine ⟨⟨i,W,hw,fun _ hy => (hW hy).1.1,F,
    fun y hy => (hf y (hW hy).1).continuousAt.continuousWithinAt,?_,u,v,hu,hv,
    fun _ hy => (hW hy).2.1,fun _ hy => (hW hy).2.2⟩,hm⟩
  intro y hy
  have hne : t y ≠ 0 := div_ne_zero (s.ne _ _ (hW hy).1.1) ha
  dsimp only [F]
  rw [Complex.exp_add,Complex.exp_log hne,Complex.exp_log ha]
  exact div_mul_cancel₀ _ ha


variable {r : ℕ} [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] {μ : Measure X}
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) μ k b)

private def localForm (P : Patch s g) : m.B :=
  m.D.dc (m.lift P.u) - m.D.d (m.lift P.v)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem agree (P Q : Patch s g) {x : X} (hx : x ∈ P.W) (hy : x ∈ Q.W) :
    m.ev x (localForm s g m P) = m.ev x (localForm s g m Q) := by
  unfold localForm
  rw [map_sub,map_sub,m.dc P.hu,m.d P.hv,m.dc Q.hu,m.d Q.hv,id_eq]
  have h := congrArg put (overlap s g P Q hx hy)
  rw [map_sub,map_sub] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem local_curl (cover : ∀ x : X, ∃ i, x ∈ U i)
    (P : Patch s g) {x : X} (hx : x ∈ P.W) :
    m.ev x (m.D.d (localForm s g m P)) = put (g.curvature cover x) := by
  have he : P.u =ᶠ[𝓝 x] g.frameWeight (s.p P.i) :=
    (P.opened.eventually_mem hx).mono (fun y hy => P.weight y hy)
  have hd : levi (H n) P.u x = levi (H n) (g.frameWeight (s.p P.i)) x :=
    Connection.ddc_congr (Coordinates.pull_eventually (H n) x he)
  unfold localForm
  rw [map_sub,m.D.d_sq,sub_zero,← Forms.Calculus.ddc,m.ddc P.hu,id_eq,hd,
    g.curvature_frame cover (s.sub P.i (P.sub hx))]

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem derivative_congr {A B : m.B} {x : X}
    (he : ∀ᶠ y in 𝓝 x, m.ev y A = m.ev y B) :
    m.ev x (m.D.d A) = m.ev x (m.D.d B) := by
  have hx : x ∉ m.rep.support (A - B) := by
    rw [m.supp]
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [he] with y hy
    exact (map_sub (m.ev y) A B).trans (sub_eq_zero.mpr hy)
  have h₁ : x ∉ m.rep.support (m.D.d (A - B)) := mt (@m.rep.dsupp (A - B) x) hx
  rw [m.supp] at h₁
  have h₂ : m.ev x (m.D.d (A - B)) = 0 := of_not_not fun h => h₁ (subset_closure h)
  rw [map_sub,map_sub,sub_eq_zero] at h₂
  exact h₂

private theorem weighted_sum {R : Type} [Ring R] [Algebra ℂ R] {S : Type} [Fintype S]
    (v : R) (f : S → ℝ) (h : ∑ i, f i = 1) :
    ∑ i, algebraMap ℂ R (f i) * v = v := by
  rw [← Finset.sum_mul,← map_sum,← Complex.ofReal_sum,h,Complex.ofReal_one,map_one,one_mul]

/-- A smooth comparison to locally constant transitions yields a global
form whose exterior derivative agrees with the curvature near Y. -/
theorem primitive (s : SmoothFlatNear L Y) (cover : ∀ x : X, ∃ i, x ∈ U i) (hY : IsCompact Y) :
    ∃ A : m.B, ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, m.ev y (m.D.d A) = put (g.curvature cover y) := by
  classical
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let W := fun P : Patch s g => P.W
  have hW : Y ⊆ ⋃ P, W P := fun _ hx => mem_iUnion.mpr (patch_at s g hx)
  obtain ⟨K,hK,hYK,hKW⟩ := exists_compact_between hY
    (isOpen_iUnion (fun P : Patch s g => P.opened)) hW
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover W (fun P => P.opened) hKW
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H n) hK.isClosed
    (fun i : ↥t => W i.val) (fun i => i.val.opened) (by
      intro x hx
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hi'⟩)
  have hr (i : ↥t) : Regular (H n) (id : X → X) (φ i) :=
    fun x => Coordinates.smooth_pull ((φ i).contMDiff x)
  let A := ∑ i : ↥t, m.lift (φ i) * localForm s g m i.val
  have ha (P : Patch s g) (x : X) (hx : x ∈ K) (hy : x ∈ P.W) :
      m.ev x A = m.ev x (localForm s g m P) := by
    unfold A
    rw [map_sum]
    simp_rw [map_mul,m.value (hr _),put_scalar,id_eq]
    refine Eq.trans ?_ (weighted_sum (m.ev x (localForm s g m P)) (fun i => φ i x)
      (φ.sum_finsupport' x hx (Finset.subset_univ _)))
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (φ i) x = 0
    · rw [hi,Complex.ofReal_zero,map_zero,zero_mul,zero_mul]
    · rw [agree s g m i.val P (hφ i (subset_tsupport _ hi)) hy]
  refine ⟨A,fun x hx => ?_⟩
  filter_upwards [isOpen_interior.eventually_mem (hYK hx)] with y hy
  obtain ⟨P,hp⟩ := mem_iUnion.mp (hKW (interior_subset hy))
  refine (derivative_congr m ?_).trans (local_curl s g m cover P hp)
  filter_upwards [isOpen_interior.eventually_mem hy,P.opened.eventually_mem hp] with z hz hz'
  exact ha P z (interior_subset hz) hz'

end SmoothFlatNear


attribute [local instance] OnOpen.complexCharts OnOpen.complexStructure

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    {k : Kahler.Background (H n) X}
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)
    {Ω : TopologicalSpace.Opens X} (hne : Nonempty Ω) [SigmaCompactSpace Ω]
    {Y : Set X} {ν : Measure Ω} {κ : Kahler.Form (H n) Ω}
    (m : Kahler.Model (OnOpen.oriented hne C) (id : Ω → Ω) ν κ.toBackground
      (LinearEquiv.refl ℂ (H n)))
    {J : Type} {U : J → Set X} {L : Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i)

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H n)) C continuous_id hk hd hv)

/-- Pair an exact curvature near the support with the closed divisor
current. This argument does not require the support to be smooth. -/
theorem qOmega_zero_of_smoothFlatNear (hY : IsCompact Y) (s : SmoothFlatNear L Y)
    {TD : m.B →+ ℝ} {T : (modelX).B →+ ℝ}
    (hp : DivisorPush N C hk hd hv hne m Y TD T)
    (hc : ∀ v, T ((modelX).D.d v) = 0) (g : Reference L) :
    qOmega N C hk hd hv cover T g = 0 := by
  obtain ⟨A,hA⟩ := SmoothFlatNear.primitive g (modelX) s cover hY
  have hz := hc (A * (modelX).Ω ^ (n-2))
  rw [(modelX).D.d_mul,(modelX).d_omega_power,mul_zero,add_zero] at hz
  have ht := DivisorPush.vanish N C hk hd hv hne m hp
    ((ambientCurvature N C hk hd hv cover g - (modelX).D.d A) * (modelX).Ω ^ (n-2))
    (by
      intro x hx
      filter_upwards [hA x hx] with y hy
      rw [map_mul,map_sub,ambientCurvature_eval,hy,sub_self]
      exact zero_mul ((modelX).ev y ((modelX).Ω ^ (n-2))))
  rw [sub_mul,map_sub,hz,sub_zero] at ht
  unfold qOmega
  rw [ht,zero_div]

end DivisorNeighborhoods.Trace
