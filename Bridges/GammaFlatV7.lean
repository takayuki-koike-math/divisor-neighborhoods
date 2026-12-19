module

public import Bridges.GammaGluingV7
public import Bridges.CurveIntrinsicV7

/-!
# The exclusion of class (β) in the proof of Theorem 1.2

The fiber retraction comes from the projection to the elliptic curve.
In a flat defining system the modulus of the normal coordinate is well
defined. At a maximum on the closure of the domain, the leaf through
the point lies outside the domain. Restrict the boundary equation to
the leaf to test the sign of its Levi form.
-/

@[expose] public section
noncomputable section

namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set
open Kahler Exterior Coefficients VersionSeven.CurveEquations
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

namespace FlatNeighborhood

/-- A second derivative along a real line through a local minimum. -/
private theorem minimum_line {a : H 2} {f : H 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f a) (v : H 2) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f a ≤ f (a + t • v)) :
    fderiv ℝ f a v = 0 ∧ 0 ≤ fderiv ℝ (fderiv ℝ f) a v v := by
  let g : ℝ → H 2 := fun t => a + t • v
  have hg (t : ℝ) : HasDerivAt g v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add a
  have g₀ : g 0 = a := by simp [g]
  let h (t : ℝ) := fderiv ℝ f (g t) v
  have hd : HasDerivAt h (fderiv ℝ (fderiv ℝ f) a v v) 0 := by
    have hd' : DifferentiableAt ℝ (fderiv ℝ f) (g 0) := by
      rw [g₀]
      exact (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h' := (hd'.hasFDerivAt.comp_hasDerivAt 0 (hg 0)).clm_apply (hasDerivAt_const 0 v)
    simp only [map_zero,add_zero,g₀] at h'
    exact h'
  have ht : Tendsto g (𝓝 0) (𝓝 a) := g₀ ▸ (hg 0).continuousAt
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (f ∘ g) (h t) t := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t hft
    exact (hft.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hg t)
  have hm' : IsLocalMin (f ∘ g) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), f (g 0) ≤ f (g t)
    rw [g₀]
    exact hm
  have h₀ : h 0 = 0 := hs.self_of_nhds.deriv.symm.trans hm'.deriv_eq_zero
  refine ⟨by simpa [h,g₀] using h₀,?_⟩
  by_contra! hn
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t < 0 := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
      self_mem_nhdsWithin] with t hdt ht
    have hp : 0 < t := ht
    change t⁻¹ • (h (0 + t) - h 0) < 0 at hdt
    rw [zero_add,h₀,sub_zero,smul_eq_mul] at hdt
    exact neg_of_mul_neg_right hdt (inv_nonneg.mpr hp.le)
  obtain ⟨u,hu,hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hneg.and ((hs.and hm).filter_mono nhdsWithin_le_nhds))
  obtain ⟨t,ht',htu⟩ := exists_between (show 0 < u from hu)
  have hh (s : ℝ) (hs' : s ∈ Icc 0 t) : HasDerivAt (f ∘ g) (h s) s := by
    rcases hs'.1.eq_or_lt with h0|hp
    · subst s; exact hs.self_of_nhds
    · exact (hI ⟨hp,hs'.2.trans_lt htu⟩).2.1
  obtain ⟨s,hst,he⟩ := exists_hasDerivAt_eq_slope (f ∘ g) h ht'
    (fun u hu => (hh u hu).continuousAt.continuousWithinAt)
    (fun u hu => hh u (Ioo_subset_Icc_self hu))
  have hlt := (hI ⟨hst.1,hst.2.trans htu⟩).1
  apply hlt.not_ge
  rw [he,Function.comp_apply,Function.comp_apply,g₀]
  exact div_nonneg (sub_nonneg.mpr (hI ⟨ht',htu⟩).2.2) (sub_nonneg.mpr ht'.le)

/-- The tangent to a regular holomorphic level lies in the complex
tangent to any smooth hypersurface supporting that level. The Levi
form in the direction of this tangent is nonnegative if the level
lies on the nonnegative side. -/
theorem leaf_minimum {w : H 2 → ℂ} {f : H 2 → ℝ} {x : H 2}
    (hw : AnalyticAt ℂ w x) (hreg : fderiv ℂ w x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) (hm : ∀ᶠ y in 𝓝 x, w y = w x → f x ≤ f y) :
    ∃ v : H 2, Kahler.ComplexTangent (fderiv ℝ f x) v ∧ v ≠ 0 ∧
      0 ≤ thetaEntry (Connection.ddc f x) v := by
  let e : ℂ ≃L[ℂ] H 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let g := fun z => e (w z - w x)
  have hg : AnalyticAt ℂ g x := (e.analyticAt _).comp (hw.sub analyticAt_const)
  have ht : Function.Surjective (fderiv ℂ g x) := by
    have hd := e.hasFDerivAt.comp x (hw.differentiableAt.hasFDerivAt.sub_const (w x))
    rw [show fderiv ℂ g x = _ from hd.fderiv]
    apply e.surjective.comp
    obtain ⟨v,hv⟩ : ∃ v, fderiv ℂ w x v ≠ 0 := by
      by_contra! h
      exact hreg (ContinuousLinearMap.ext h)
    intro a
    exact ⟨(a / fderiv ℂ w x v) • v,by rw [map_smul,smul_eq_mul]; exact div_mul_cancel₀ _ hv⟩
  have h₀ : g x = 0 := by simp [g]
  obtain ⟨m,hm',φ,hx,_,hz,hφ,hφ',hl⟩ := Slice.submersion_form hg ht h₀ univ_mem
  have : m = 1 := by omega
  subst m
  have ho : 0 ∈ φ.target := hz ▸ φ.map_source hx
  have h0 : φ.symm 0 = x := by rw [← hz,φ.left_inv hx]
  have ha := hφ' _ ho
  have hc : ContDiffAt ℝ 2 f (φ.symm 0) := h0.symm ▸ hf
  have hF : ContDiffAt ℝ 2 (f ∘ φ.symm) 0 := hc.comp _ ha.restrictScalars.contDiffAt
  have hleaf (u : H 2) (hu : u 1 = 0) :
      ∀ᶠ t in 𝓝 (0 : ℝ), (f ∘ φ.symm) 0 ≤ (f ∘ φ.symm) (0 + t • u) := by
    have hh : Tendsto (fun t : ℝ => (0 : H 2) + t • u) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => (0 : H 2) + t • u) from by fun_prop).tendsto 0
    have hh' : Tendsto φ.symm (𝓝 0) (𝓝 x) := h0 ▸ ha.continuousAt
    filter_upwards [hh.eventually (φ.open_target.eventually_mem ho),
      hh.eventually (hh'.eventually hm)] with t ht' htm
    rw [Function.comp_apply,h0,Function.comp_apply]
    apply htm
    have he := congrFun (hl (φ.symm (0 + t • u))) 0
    rw [φ.right_inv ht'] at he
    change (0 + t • u) 1 = w (φ.symm (0 + t • u)) - w x at he
    exact sub_eq_zero.mp (he.symm.trans (by simp [hu]))
  let u : H 2 := ![1,0]
  obtain ⟨hd,hdd⟩ := minimum_line hF u (hleaf u rfl)
  obtain ⟨hi,hii⟩ := minimum_line hF (Complex.I • u) (hleaf _ (by simp [u]))
  let L := fderiv ℝ φ.symm (0 : H 2)
  have hL : L (Complex.I • u) = Complex.I • L u := by
    unfold L
    rw [(ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars',map_smul]
  have hne : L u ≠ 0 := by
    have he : φ ∘ φ.symm =ᶠ[𝓝 (0 : H 2)] id := by
      filter_upwards [φ.open_target.eventually_mem ho] with z hm'
      exact φ.right_inv hm'
    have hh := he.fderiv_eq (𝕜 := ℝ)
    have hds : DifferentiableAt ℝ φ (φ.symm 0) := by
      rw [h0]; exact (hφ _ hx).restrictScalars.differentiableAt
    rw [fderiv_comp _ hds ha.restrictScalars.differentiableAt,fderiv_id] at hh
    intro hn
    have h := congrArg (fun M : H 2 →L[ℝ] H 2 => M u) hh
    change fderiv ℝ φ (φ.symm 0) (L u) = u at h
    rw [hn,map_zero] at h
    exact zero_ne_one (congrFun h 0)
  rw [fderiv_comp _ (hc.differentiableAt (by simp)) ha.restrictScalars.differentiableAt,
    ContinuousLinearMap.comp_apply,h0] at hd hi
  refine ⟨L u,⟨hd,by rw [← hL]; exact hi⟩,hne,?_⟩
  have hpos : 0 ≤ thetaEntry (Connection.ddc (f ∘ φ.symm) 0) u := by
    rw [thetaEntry,ddc_eval hF,Complex.ofReal_re,smul_smul,Complex.I_mul_I,neg_one_smul,
      map_neg,sub_neg_eq_add]
    exact div_nonneg (add_nonneg hii hdd) (by positivity)
  rw [Connection.ddc_pullback ha hc,h0,thetaEntry,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    at hpos
  have he : L ∘ ![u,Complex.I • u] = ![L u,Complex.I • L u] := by
    funext i
    fin_cases i
    · rfl
    · exact hL
  change 0 ≤ (Connection.ddc f x (L ∘ ![u,Complex.I • u])).re at hpos
  rw [he] at hpos
  exact hpos

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    {Y : Set X} [IsManifold 𝓘(ℂ,H 2) ∞ X]

/-- Regularity of a defining equation persists on an open neighborhood
of each point of the curve. -/
theorem regular_near (a : Transverse Y) {p : X} (hp : p ∈ Y) (ha : p ∈ a.V) :
    ∀ᶠ x in 𝓝 p, x ∈ a.V ∧
      fderiv ℂ (a.f ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0 := by
  let c := chartAt (H 2) p
  have hc : p ∈ c.source := mem_chart_source _ _
  have hf : AnalyticAt ℂ (a.f ∘ c.symm) (c p) := ChartStalk.analytic hc
    ((a.isOpen.eventually_mem ha).mono fun t ht => a.hol.contMDiffAt (a.isOpen.mem_nhds ht))
  filter_upwards [a.isOpen.eventually_mem ha,c.open_source.eventually_mem hc,
    (c.continuousAt hc).eventually (hf.fderiv.continuousAt.eventually_ne (a.regular p ha hp))]
    with x hx hc' hn
  refine ⟨hx,?_⟩
  intro he
  let d := chartAt (H 2) x
  have hd : x ∈ d.source := mem_chart_source _ _
  have hg : AnalyticAt ℂ (a.f ∘ d.symm) (d x) := ChartStalk.analytic hd
    ((a.isOpen.eventually_mem hx).mono fun t ht => a.hol.contMDiffAt (a.isOpen.mem_nhds ht))
  have h : a.f ∘ c.symm =ᶠ[𝓝 (c x)] (a.f ∘ d.symm) ∘ (d ∘ c.symm) := by
    filter_upwards [(c.tendsto_symm hc').eventually (d.open_source.eventually_mem hd)] with t ht
    simp only [Function.comp_apply,d.left_inv ht]
  have h' : (d ∘ c.symm) (c x) = d x := by rw [Function.comp_apply,c.left_inv hc']
  apply hn
  change fderiv ℂ (a.f ∘ d.symm) (d x) = 0 at he
  rw [h.fderiv_eq,fderiv_comp _ (h'.symm ▸ hg.differentiableAt)
    (Gluing.analytic_change hc' hd).differentiableAt,h',he,ContinuousLinearMap.zero_comp]

/-- On a regular level in a flat chart, the modulus cannot attain its
maximum inside a domain or at a strongly pseudoconcave boundary. -/
theorem no_maximum (a : Transverse Y) {x : X} (hx : x ∈ a.V)
    (hr : fderiv ℂ (a.f ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0)
    {U : Set X} (ho : IsOpen U) (hb : StrongBoundary U) (hu : x ∈ closure U)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ U → ‖a.f y‖ ≤ ‖a.f x‖) : False := by
  let c := chartAt (H 2) x
  let w := a.f ∘ c.symm
  have hc : x ∈ c.source := mem_chart_source _ _
  have hw : AnalyticAt ℂ w (c x) := ChartStalk.analytic hc
    ((a.isOpen.eventually_mem hx).mono fun t ht => a.hol.contMDiffAt (a.isOpen.mem_nhds ht))
  have he : w (c x) = a.f x := by simp [w,c.left_inv hc]
  have hleaf : ∀ᶠ z in 𝓝 (c x), w z = w (c x) → c.symm z ∉ U := by
    filter_upwards [(c.tendsto_symm hc).eventually (eventually_eventually_nhds.mpr hm),
      hw.eventually_analyticAt,hw.fderiv.continuousAt.eventually_ne hr,
      c.open_target.eventually_mem (c.map_source hc)] with z hz ha hn ht
    intro he' hu'
    have hmax : IsLocalMax (norm ∘ w) z := by
      filter_upwards [(c.continuousAt_symm ht).eventually hz,
        (c.continuousAt_symm ht).eventually (ho.eventually_mem hu')] with t hh ht'
      change ‖w t‖ ≤ ‖w z‖
      rw [he',he]
      exact hh ht'
    have heq : w =ᶠ[𝓝 z] (fun _ => w z) :=
      Complex.eventually_eq_of_isLocalMax_norm
        (ha.eventually_analyticAt.mono fun _ h => h.differentiableAt) hmax
    apply hn
    rw [heq.fderiv_eq,fderiv_const_apply]
  have hn : x ∉ U := by
    have hh := hleaf.self_of_nhds rfl
    rwa [c.left_inv hc] at hh
  have hfront : x ∈ frontier U := by rw [frontier,ho.interior_eq]; exact ⟨hu,hn⟩
  obtain ⟨R,hR,h₀,_,hU,_,hneg⟩ := hb x hfront
  let f := localFn (H 2) R x
  have hmin : ∀ᶠ z in 𝓝 (c x), w z = w (c x) → f (c x) ≤ f z := by
    filter_upwards [hleaf,(c.tendsto_symm hc).eventually hU] with z hz hne
    intro h
    have h₁ : f (c x) = 0 := (localFn_center (E := H 2) R x).trans h₀
    rw [h₁]
    exact le_of_not_gt fun h' => hz h (hne.mpr h')
  obtain ⟨v,ht,hv,hpos⟩ := leaf_minimum hw hr hR.self_of_nhds.two hmin
  exact (hneg v ht hv).not_ge hpos

end FlatNeighborhood

section Exclusion
variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]

/-- Local defining equations for the curve with unitary locally
constant transitions on full ambient overlaps. -/
def FlatNeighborhood (Y : Set X) : Prop :=
  ∃ (I : Type) (a : I → Transverse Y) (t : Ueda.Flat.Cocycle (fun i => (a i).V)),
    Y ⊆ ⋃ i, (a i).V ∧
    ∀ i j x, x ∈ (a i).V → x ∈ (a j).V →
      (a i).f x = t.toComplex (fun i => (a i).V) i j x * (a j).f x

/-- The exclusion used at the end of §3, v7, lines 974–976. -/
theorem FlatNeighborhood.exclusion [IsManifold 𝓘(ℂ,H 2) ∞ X]
    {Y : Set X} (hf : FlatNeighborhood Y) (ρ : X → ℝ) :
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧
      ∀ U, Candidate ρ StrongBoundary U → ¬ closure U ⊆ V := by
  obtain ⟨I,a,t,hc,he⟩ := hf
  let r (x : X) := if h : ∃ i, x ∈ (a i).V then ‖(a h.choose).f x‖ else 0
  have hr (i : I) {x : X} (hx : x ∈ (a i).V) : r x = ‖(a i).f x‖ := by
    have h : ∃ j, x ∈ (a j).V := ⟨i,hx⟩
    unfold r
    rw [dite_eq_left h,he _ i x h.choose_spec hx,norm_mul,t.toComplex_unit,one_mul]
  let V := interior {x : X | ∃ i, x ∈ (a i).V ∧
    fderiv ℂ ((a i).f ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0}
  refine ⟨V,isOpen_interior,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hy)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [regular_near (a i) hy hi] with x hx
    exact ⟨i,hx⟩
  intro U hU hcl
  have hcont : ContinuousOn r (closure U) := by
    intro x hx
    obtain ⟨i,hi,_⟩ := interior_subset (hcl hx)
    have h : ContinuousAt (a i).f x :=
      ((a i).hol.contMDiffAt ((a i).isOpen.mem_nhds hi)).continuousAt
    exact (h.norm.congr_of_eventuallyEq
      (((a i).isOpen.eventually_mem hi).mono fun _ hz => hr i hz)).continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := hU.compact.exists_isMaxOn hU.connected.nonempty.closure hcont
  obtain ⟨i,hi,hd⟩ := interior_subset (hcl hx)
  apply no_maximum (a i) hi hd hU.isOpen hU.boundaryCondition hx
  filter_upwards [(a i).isOpen.eventually_mem hi] with z hz
  intro hu
  rw [← hr i hz,← hr i hi]
  exact hmax (subset_closure hu)

end Exclusion

/-- The finite-valued restriction in Theorem 1.2(3), tested using the
ANNS subharmonicity predicate on holomorphic discs. -/
def pshRestriction {Y : Type} [TopologicalSpace Y] {A : Atlas Y}
    (h : A.Pure 2) (W : Set Y) (Φ : Y → WithTop ℝ) : Prop :=
  ∃ f : Y → ℝ, Lecture.Plurisubharmonic h f W ∧ ∀ y ∈ W, Φ y = ↑(f y)

/-- Only the exclusion of the value +∞ at the curve is needed from
Koike–Ogawa 1.5. Compactness gives a bound uniform on an open set. -/
theorem bound_of_finite {Y : Type} [TopologicalSpace Y] {A : Atlas Y}
    (h : A.Pure 2) (ρ : Y → ℝ) (hk : IsCompact {y | ρ y = 0})
    (hn : {y | ρ y = 0}.Nonempty)
    (hf : ∀ V : Set Y, IsOpen V → {y | ρ y = 0} ⊆ V →
      ∀ Φ : Y → WithTop ℝ, ContinuousOn Φ V → pshRestriction h (V \ {y | ρ y = 0}) Φ →
      ∀ y, ρ y = 0 → Φ y ≠ ⊤) :
    BoundedPSH ρ (pshRestriction h) := by
  intro V ho hv Φ hc hp
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hn (hc.mono hv)
  obtain ⟨a,he⟩ := WithTop.ne_top_iff_exists.mp (hf V ho hv Φ hc hp x hx)
  let W := {y | y ∈ V ∧ Φ y < ↑(a + 1)}
  refine ⟨interior W,isOpen_interior,?_,fun y hy => (interior_subset hy).1,
    a + 1,fun y hy => (interior_subset hy).2.le⟩
  intro y hy
  have hl : Φ y < ↑(a + 1) := by
    apply lt_of_le_of_lt (hmax hy)
    rw [← he,WithTop.coe_lt_coe]
    linarith
  apply mem_interior_iff_mem_nhds.mpr
  exact inter_mem (ho.mem_nhds (hv hy))
    ((hc.continuousAt (ho.mem_nhds (hv hy))).preimage_mem_nhds (gt_mem_nhds hl))

open Projection

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    [T2Space X] [SigmaCompactSpace X]
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- The retraction and the embedded elliptic curve used in both
applications of Koike–Ogawa. -/
def SquareRetraction {Z : Type} [TopologicalSpace Z] (A : Atlas Z) (Y : Set Z) : Prop :=
  ∃ (p : Z → Square) (s : Square → Z), A.Regular squareAtlas p ∧
    squareAtlas.ProperEmbedding A s ∧ Function.LeftInverse p s ∧ range s = Y

omit [SigmaCompactSpace X] in
/-- The open tube meets the entire zero section of the fiber.
Indeed that intersection is open in the elliptic curve and closed
by compactness of the curve in the tube. The section is holomorphic
by the embedding criterion in ANNS III.2.9. -/
theorem SuspensionCharts.fiber_retraction (D : SuspensionCharts X S)
    (M : TubeMap T (range D.zero)) {U : Set X} (ho : IsOpen U)
    {z : Circle} (he : Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    {A : Atlas (F z)} {k : A.Pure 2}
    (hw : A.Regular D.atlas (M.total z)) (hi : Immersive k D.pure (M.total z)) :
    SquareRetraction A (T.curve z) := by
  let : T2Space K := M.embedding.t2Space
  let : ∀ t, T2Space (F t) := fun t => (T.embedding t).t2Space
  let : ConnectedSpace Square := connectedSpace_iff_univ.mpr
    (SquareCurve.geometry (Y := (univ : Set Square)) ⟨(Homeomorph.Set.univ _).symm⟩).2
  let j := M.total z
  have hj : Atlas.Embedding A D.atlas j := by
    refine ⟨fun y => ?_, M.embedding.comp (T.embedding z)⟩
    exact (Atlas.immersionAt_iff (hw y) (k.admitted y) (D.pure.admitted (j y))
      (k.mem y) (D.pure.mem (j y))).mpr (hi y)
  have hmem (y : F z) : j y ∈ U ∧ D.projection (j y) = (z : ℂ) := by
    have h : j y ∈ range (M.total z) := mem_range_self y
    rw [he] at h
    exact h
  let p := fun y => (D.base (j y)).1
  have hp : A.Regular squareAtlas p := fun y =>
    (Atlas.fst squareAtlas (Atlas.line.openAtlas S) _).comp ((D.regular_base _).comp (hw y))
  obtain ⟨hk,hc⟩ := (T.square z).geometry
  obtain ⟨y,hy⟩ := hc.nonempty
  let t := (D.base (j y)).2
  have ht : (t : ℂ) = z := (hmem y).2
  let g := fun w : Square => D.zero (w,t)
  have hg : squareAtlas.Regular D.atlas g := by
    intro w
    have hr : squareAtlas.RegularAt (Atlas.line.openAtlas S) (fun _ => t) w :=
      (Atlas.to_open_iff S _).mpr <| Atlas.line_iff.mpr (Atlas.good_const (t : ℂ))
    exact (D.regular_zero _).comp ((Atlas.identity squareAtlas w).pair hr)
  have hbase (w : Square) : D.base (g w) = (w,t) := D.base_zero _
  have hcurve (v : F z) (hv : v ∈ T.curve z) : g (p v) = j v := by
    obtain ⟨u,hu⟩ := (M.zero _).mpr hv
    change D.zero u = j v at hu
    have hb : D.base (j v) = u := by rw [← hu,D.base_zero]
    have heq : (p v,t) = u := by
      rw [← hb]
      refine Prod.ext rfl ?_
      exact Subtype.ext (ht.trans (hmem v).2.symm)
    exact (congrArg D.zero heq).trans hu
  have hall (w : Square) : g w ∈ range j := by
    have heq : g ⁻¹' U = g ⁻¹' (j '' T.curve z) := by
      ext u
      constructor
      · intro hu
        have hr : g u ∈ range (M.total z) := by
          rw [he]
          refine ⟨hu,?_⟩
          change ((D.base (g u)).2 : ℂ) = z
          rw [hbase,ht]
        obtain ⟨v,hv⟩ := hr
        exact ⟨v,(M.zero _).mp ⟨(u,t),hv.symm⟩,hv⟩
      · rintro ⟨v,_,hv⟩
        change g u ∈ U
        rw [← hv]
        exact (hmem v).1
    have hclosed : IsClosed (g ⁻¹' U) := by
      rw [heq]
      exact (hk.image hj.embedding.continuous).isClosed.preimage hg.continuous
    have hne : (g ⁻¹' U).Nonempty := ⟨p y, by
      change g (p y) ∈ U
      rw [hcurve y hy]
      exact (hmem y).1⟩
    have hu : g ⁻¹' U = univ := IsClopen.eq_univ ⟨hclosed,ho.preimage hg.continuous⟩ hne
    have hm : w ∈ g ⁻¹' U := hu.symm ▸ mem_univ _
    rw [heq] at hm
    obtain ⟨v,_,hv⟩ := hm
    exact ⟨v,hv⟩
  choose s hs using hall
  have hh : squareAtlas.Regular A s := by
    intro w
    apply hj.cancel.mp
    rw [show j ∘ s = g from funext hs]
    exact hg w
  have hr : Function.LeftInverse p s := fun w =>
    congrArg (fun u => (D.base u).1) (hs w) |>.trans (congrArg Prod.fst (hbase w))
  refine ⟨p,s,hp,AnalyticGeometry.SmoothLocus.section_embedding hh hp hr,hr,?_⟩
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact (M.zero _).mp ⟨(w,t),(hs w).symm⟩
  · intro hv
    exact ⟨p v,hj.embedding.injective ((hs _).trans (hcurve v hv))⟩

/-- Use the same type of a smooth curve as in Theorem 1.3(2). The
exclusion of class (β) is internal. The criteria for the type of
the suspension, tubes, potentials and Koike–Ogawa inputs remain. -/
theorem theorem_1_2_of_suspension (D : SuspensionCharts X S)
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
    (∀ z, ¬ TorsionNormal z → ¬ finiteType z) →
    (∀ z, SquareRetraction (W z) (T.curve z) → ClassGamma finiteType flat z → ¬ Linearizable z) →
    (∀ z, ¬ RootParameter z → ¬ Linearizable z →
      ∀ V : Set (F z), IsOpen V → T.curve z ⊆ V →
      ∀ Φ : F z → WithTop ℝ, ContinuousOn Φ V → pshOn z (V \ T.curve z) Φ →
      ∀ y ∈ T.curve z, Φ y ≠ ⊤) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      ClassGamma finiteType flat z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)} := by
  obtain ⟨W,k,hw,hi,h⟩ := theorem_1_2_of_gluing D M U ho he
  have hret := fun z => D.fiber_retraction M ho (he z) (hw z) (hi z)
  refine ⟨W,k,hw,hi,hret,?_⟩
  let := D.pure.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  intro flat pshOn finiteType hfinite ht hu hi' hiii hko
  refine h finiteType flat pshOn (fun z => hfinite z (hret z)) ht hu hi'
    (fun z hz => FlatNeighborhood.exclusion hz (T.radial z)) ?_ ?_
  · intro z hz
    exact ⟨fun hr => hz.1 (hfinite z (hret z) (holonomy_zero z) (holonomy_multiplier z) hr
      (iterate_ne_id_germ z)),hiii z (hret z) hz⟩
  · intro z hr hl
    let : T2Space K := M.embedding.t2Space
    let : ∀ t, T2Space (F t) := fun t => (T.embedding t).t2Space
    obtain ⟨hk,hc⟩ := (T.square z).geometry
    exact bound_of_finite (k z) (T.radial z) hk hc.nonempty (hko z hr hl)

end DivisorNeighborhoods.Gamma
