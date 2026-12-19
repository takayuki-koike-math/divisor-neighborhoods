module

public import Bridges.CurveInputV7
public import ANNS.ChapterIII.ComplexSubmanifold

/-!
# The smooth reduced curve in Theorem 1.3 (2)

The divisor D = Y has multiplicity one on its support. Start with local
coordinates exhibiting Y as a complex submanifold and recover the
nonzero differential for the equations chosen from the Weil divisor.
A smooth ambient Riemannian metric supplies the distance in the two
external inputs from Ueda. Its existence is proved by a partition of unity.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open CategoryTheory Bundle Kahler
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

section Retraction
variable {Z I : Type} [TopologicalSpace Z] {Y N : Set Z} {W : I → Set Z}

/-- Pull the unitary transition functions on Y back by the retraction
used in v7, lines 288–296. Values of r outside N are immaterial.
The original indices and all transition values over Y are retained. -/
def flatExtension (ho : ∀ i, IsOpen (W i)) (hc : Y ⊆ ⋃ i, W i)
    (t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → Z) ⁻¹' W i))
    (hN : IsOpen N) (hi : Y ⊆ N) (r : Z → Y) (hr : ContinuousOn r N)
    (fix : ∀ y : Y, r y = y) :
    Ueda.Flat.NeighborhoodCocycleExtension Y W t I := by
  let U := fun i => (Subtype.val : Y → Z) ⁻¹' W i
  let V := fun i => W i ∩ (N ∩ r ⁻¹' U i)
  have hV (i : I) : IsOpen (V i) :=
    (ho i).inter (hr.isOpen_inter_preimage hN ((ho i).preimage continuous_subtypeVal))
  have hm (i j : I) : Continuous (fun p : ↥(V i ∩ V j) => r p.val) :=
    hr.comp_continuous continuous_subtypeVal (fun p => p.property.1.2.1)
  let P : Ueda.Flat.Cocycle V := ⟨fun i j => LocallyConstant.comap
    ⟨fun p => ⟨r p.val,p.property.1.2.2,p.property.2.2.2⟩, (hm i j).subtype_mk _⟩
    (t.val i j), by
      intro i j k x hx hy hz
      exact t.law U i j k (r x) hx.2.2 hy.2.2 hz.2.2⟩
  refine ⟨V,hV,id,fun _ _ h => h.1,?_,P,?_⟩
  · intro x hx
    obtain ⟨i,hi'⟩ := mem_iUnion.mp (hc hx)
    refine mem_iUnion.mpr ⟨i,hi',hi hx,?_⟩
    change r x ∈ U i
    rw [fix ⟨x,hx⟩]
    exact hi'
  · intro i j x hx hy
    have e : P.toComplex V i j x.val = t.toComplex U i j (r x.val) := by
      rw [P.toComplex_on V _ _ _ hx hy,t.toComplex_on U _ _ _ hx.2.2 hy.2.2]
      rfl
    rw [e,fix]
    rfl

end Retraction

section Divisor
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object}

variable (F : WeilFrames A D) (hc : IsCompact (supportOf A D))
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)

include hc hred in
/-- At a point of a reduced divisor, (4.6) identifies its principal
ideal with the ideal of the support. Apply it to a transverse coordinate. -/
theorem curve_coordinate_factor {x : X} (hx : x ∈ supportOf A D)
    {i : X} (hi : x ∈ F.frames.W i) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {V : Set X}, IsOpen V → x ∈ V →
    ∀ f : X → ℂ, ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ f V →
      (∀ y ∈ V, y ∈ supportOf A D → f y = 0) →
      ∃ b : X → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ b y) ∧
        ∀ᶠ y in 𝓝 x, f y = (F.frames.equations h).w i y * b y := by
  let := h.charted
  let := h.complex ∞
  intro V hV hv f hf hz
  have hne : D ≠ 0 := fun he => (show (supportOf A D).Nonempty from ⟨x,hx⟩).ne_empty
    ((Weil.support_empty D).mpr he)
  obtain ⟨P,hP,hm⟩ := attained hc hne
  rw [hred P hP] at hm
  have hi' := (F.cofinal h hc x i hi 1).1
  simp only [hm,Int.toNat_one,one_mul,pow_one] at hi'
  let a := Main.scalarPointGerm V hV f hf x hv
  have ha : a ∈ centerStalkIdeal 𝓘(ℂ,H 2) (supportOf A D) x := by
    rw [mem_centerStalkIdeal_representative _ _ _ _ f rfl,eventually_nhdsWithin_iff]
    filter_upwards [hV.eventually_mem hv] with y hy
    exact hz y hy
  obtain ⟨z,he⟩ := Ideal.mem_span_singleton.mp (hi' ha)
  obtain ⟨b,hb,hhol⟩ := z.property
  rw [← (show HolomorphicAlong.ofFun 𝓘(ℂ,H 2) b hhol = z from Subtype.ext hb)] at he
  refine ⟨b,by rwa [nhdsSet_singleton] at hhol,?_⟩
  rw [← nhdsSet_singleton]
  change f =ᶠ[𝓝ˢ ({x} : Set X)] fun y => (F.frames.equations h).w i y * b y
  exact Germ.coe_eq.mp (congrArg Subtype.val he)

/-- A complex submanifold chart in ANNS III.2.7 provides a local
holomorphic function vanishing on the curve with nonzero differential
in the chosen atlas. -/
theorem transverse_of_submanifold (hd : Weil.Effective D)
    (hs : IsSubmanifold A (supportOf A D))
    {x : X} (hx : x ∈ supportOf A D) :
    letI := h.charted
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∃ f : X → ℂ, ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ) ∞ f V ∧
      (∀ y ∈ V, y ∈ supportOf A D → f y = 0) ∧
      fderiv ℂ (f ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0 := by
  let := h.charted
  obtain ⟨m,r,⟨a⟩⟩ := hs.local_model ⟨x,hx⟩
  have ha : x ∈ a.e.source := a.mem
  have hr : 0 < r := by
    by_contra! hn
    have hsub : a.e.source ⊆ supportOf A D := by
      intro y hy
      apply (a.locus y hy).mpr
      funext j
      have := j.isLt
      omega
    have hm := interior_maximal hsub a.e.open_source ha
    rw [show interior (supportOf A D) = ∅ from
      DivisorEquation.empty_interior A.manifold hd] at hm
    exact hm
  let j := Fin.natAdd m (⟨0,hr⟩ : Fin r)
  let L : H (m+r) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let f : X → ℂ := fun y => a.e y j
  have good (y : X) (hy : y ∈ a.e.source) : A.Good f y :=
    Atlas.good_pi.mp (Atlas.good_chart a.admitted hy) j
  refine ⟨a.e.source,a.e.open_source,ha,f,?_,?_,?_⟩
  · intro y hy
    have hg := good y hy
    have hf := (Atlas.good_iff (h.admitted y) (h.mem y)).mp hg
    exact (contMDiffAt_iff.mpr ⟨hg.continuousAt,hf.contDiffAt.contDiffWithinAt⟩).contMDiffWithinAt
  · intro y hy hY
    exact congrFun ((a.locus y hy).mp hY) ⟨0,hr⟩
  let c := chartAt (H 2) x
  have hc : x ∈ c.source := mem_chart_source _ _
  have hf : AnalyticAt ℂ (f ∘ c.symm) (c x) :=
    (Atlas.good_iff (h.admitted x) (h.mem x)).mp (good x ha)
  have hg : AnalyticAt ℂ (c ∘ a.e.symm) (a.e x) :=
    (a.admitted.transition (h.admitted x) ha hc).2
  have hcomp : (f ∘ c.symm) ∘ (c ∘ a.e.symm) =ᶠ[𝓝 (a.e x)] L := by
    filter_upwards [a.e.open_target.eventually_mem (a.e.map_source ha),
      (a.e.tendsto_symm ha).eventually (c.open_source.eventually_mem hc)] with z hz hz'
    change a.e (c.symm (c (a.e.symm z))) j = z j
    rw [c.left_inv hz',a.e.right_inv hz]
  have hd : DifferentiableAt ℂ (f ∘ c.symm) ((c ∘ a.e.symm) (a.e x)) := by
    rw [Function.comp_apply,a.e.left_inv ha]
    exact hf.differentiableAt
  intro he
  change fderiv ℂ (f ∘ c.symm) (c x) = 0 at he
  have de := hcomp.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hd hg.differentiableAt,Function.comp_apply,a.e.left_inv ha,
    he,ContinuousLinearMap.zero_comp,L.hasFDerivAt.fderiv] at de
  have h01 : (0 : ℂ) = 1 := congrArg (fun q : H (m+r) →L[ℂ] ℂ => q (fun _ => 1)) de
  exact zero_ne_one h01

include hc hred in
/-- Nonvanishing for every local equation of the reduced Weil divisor,
including the ones chosen in the construction of the reference metric. -/
theorem curve_equation_regular (hs : IsSubmanifold A (supportOf A D))
    {x : X} (hx : x ∈ supportOf A D) {i : X} (hi : x ∈ F.frames.W i) :
    letI := h.charted
    letI := h.complex ∞
    fderiv ℂ ((F.frames.equations h).w i ∘ (chartAt (H 2) x).symm)
      (chartAt (H 2) x x) ≠ 0 := by
  let := h.charted
  let := h.complex ∞
  obtain ⟨V,hV,hv,f,hf,hz,hne⟩ := transverse_of_submanifold h F.effective hs hx
  obtain ⟨b,hb,he⟩ := curve_coordinate_factor h F hc hred hx hi hV hv f hf hz
  let c := chartAt (H 2) x
  let G := F.frames.equations h
  have ha : x ∈ c.source := mem_chart_source _ _
  have eq : f ∘ c.symm =ᶠ[𝓝 (c x)] (G.w i ∘ c.symm) * (b ∘ c.symm) :=
    (ChartStalk.tendsto ha).eventually he
  have hw : DifferentiableAt ℂ (G.w i ∘ c.symm) (c x) :=
    (G.analytic ha hi).differentiableAt
  have hg : (G.w i ∘ c.symm) (c x) = 0 := by
    rw [Function.comp_apply,c.left_inv ha]
    exact (G.support i x hi).mp hx
  intro hzero
  apply hne
  rw [eq.fderiv_eq,fderiv_mul hw (ChartStalk.analytic ha hb).differentiableAt,
    hg,hzero]
  ext v
  simp

end Divisor

section Equations
variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object}

theorem smoothReduced_of_submanifold (F : WeilFrames A D)
    (hc : IsCompact (supportOf A D)) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) :
    letI := h.charted
    letI := h.complex ∞
    (F.frames.equations h).SmoothReduced := by
  let := h.charted
  let := h.complex ∞
  intro x hx
  exact ⟨x,F.mem x,curve_equation_regular h F hc hred hs hx (F.mem x)⟩

end Equations

section Riemannian
open Bornology Manifold FiberBundle
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
local notation "E" => H 2
local notation "I" => 𝓘(ℝ,E)
variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace E X] [IsManifold I ∞ X]
local notation "T" => fun x : X => TangentSpace I x
local notation "B" => E →L[ℝ] E →L[ℝ] ℝ
local notation "G" => fun x : X => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

private theorem bounded_ellipsoid (g : B) (hp : ∀ v, v ≠ 0 → 0 < g v v) :
    IsVonNBounded ℝ {v : E | g v v < 1} := by
  have hn : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨fun _ => 1, by simp⟩
  have hcont : Continuous (fun v : E => g v v) := by fun_prop
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hn hcont.continuousOn
  have hpos := hp z (by intro he; simp [he] at hz)
  rw [NormedSpace.isVonNBounded_iff ℝ]
  apply (show Bornology.IsBounded (Metric.closedBall (0 : E) (1 + (g z z)⁻¹)) from
    Metric.isBounded_closedBall).subset
  intro v hv
  change g v v < 1 at hv
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases hv' : v = 0
  · rw [hv',norm_zero]
    positivity
  have hnv := norm_pos_iff.mpr hv'
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul,hnv.ne']
  have hm' : g z z ≤ g (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hm hs
  simp only [map_smul,smul_apply,smul_eq_mul] at hm'
  have hle : ‖v‖ ^ 2 * g z z ≤ g v v := by
    field_simp at hm'
    nlinarith
  have hl : ‖v‖ ^ 2 < (g z z)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hpos]
    exact hle.trans_lt hv
  nlinarith [sq_nonneg (‖v‖ - 1)]

private theorem model_inner :
    ∃ g : B, (∀ v w, g v w = g w v) ∧ (∀ v, v ≠ 0 → 0 < g v v) := by
  let q := (EuclideanSpace.equiv (Fin 2) ℂ).symm
  let e := q.toContinuousLinearMap.restrictScalars ℝ
  let g : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  refine ⟨g.bilinearComp e e,?_,?_⟩
  · intro v w
    exact real_inner_comm (e w) (e v)
  · intro v hv
    exact real_inner_self_pos.mpr ((map_ne_zero_iff q q.injective).mpr hv)

omit [T2Space X] [SigmaCompactSpace X] in
private theorem local_form (p x : X) (g : B) (hx : x ∈ (trivializationAt B G p).baseSet)
    (ht : x ∈ (trivializationAt E T p).baseSet) (v w : TangentSpace I x) :
    (trivializationAt B G p).symm x g v w =
      g ((trivializationAt E T p).linearMapAt ℝ x v) ((trivializationAt E T p).linearMapAt ℝ x w) := by
  let a := (trivializationAt B G p).symm x g
  let s := (trivializationAt E T p).linearMapAt ℝ x
  have h₀ : x ∈ (trivializationAt ℝ (Bundle.Trivial X ℝ) p).baseSet := by simp
  have h := inCoordinates_apply_eq₂ (𝕜 := ℝ) (ϕ := a) (v := s v) (w := s w) ht ht h₀
  have he := (trivializationAt B G p).apply_mk_symm hx g
  rw [hom_trivializationAt_apply] at he
  have he' := congrArg Prod.snd he
  change ContinuousLinearMap.inCoordinates E T (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    p x p x a = g at he'
  rw [he'] at h
  unfold s at h
  rw [Trivialization.symm_linearMapAt _ ht,Trivialization.symm_linearMapAt _ ht,
    Trivialization.linearMapAt_apply (trivializationAt ℝ (Bundle.Trivial X ℝ) p),ite_eq_left h₀] at h
  exact h.symm

/-- Patch Euclidean inner products in the tangent trivializations
of the ambient surface. This supplies the metric for the distance
in Ueda's two local statements. -/
theorem surface_metric : Nonempty (ContMDiffRiemannianMetric I ∞ E T) := by
  let C (x : X) : Set (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    {g | (∀ v w, g v w = g w v) ∧ (∀ v, v ≠ 0 → 0 < g v v)}
  have hconv (x : X) : Convex ℝ (C x) := by
    rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩ u v hu hv huv
    refine ⟨fun s t => ?_,fun w hw => ?_⟩
    · simp only [add_apply,smul_apply,ha s t,hb s t]
    · simp only [add_apply,smul_apply,smul_eq_mul]
      rcases hu.eq_or_lt with rfl|hu'
      · have h : v = 1 := by simpa using huv
        simpa [h] using hb' w hw
      exact add_pos_of_pos_of_nonneg (mul_pos hu' (ha' w hw)) (mul_nonneg hv (hb' w hw).le)
  obtain ⟨g,hg,hg'⟩ := model_inner
  have exists_section := exists_contMDiffSection_forall_mem_convex_of_local I
    (n := ⊤) (F_fiber := B) G C hconv
  suffices hex : ∃ s : Cₛ^∞⟮I; B, G⟯, ∀ x : X, s x ∈ C x by
    obtain ⟨s,hs⟩ := hex
    exact ⟨⟨s,fun x => (hs x).1,fun x => (hs x).2,
      fun x => bounded_ellipsoid (s x) (hs x).2,s.contMDiff⟩⟩
  apply exists_section
  intro p
  let e := trivializationAt B G p
  let a := trivializationAt E T p
  refine ⟨e.baseSet ∩ a.baseSet, inter_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' p))
    (a.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' p)),fun x => e.symm x g,?_,?_⟩
  · refine (e.contMDiffOn_iff (s := e.baseSet ∩ a.baseSet)
      (f := fun x => TotalSpace.mk' B x (e.symm x g)) (fun _ hx => e.mem_source.mpr hx.1)).mpr
      ⟨contMDiffOn_id,?_⟩
    refine (contMDiffOn_const (c := g)).congr ?_
    intro x hx
    exact congrArg Prod.snd (e.apply_mk_symm hx.1 g)
  intro x hx
  refine ⟨fun v w => ?_,fun v hv => ?_⟩
  · rw [local_form p x g hx.1 hx.2,local_form p x g hx.1 hx.2]
    exact hg _ _
  · rw [local_form p x g hx.1 hx.2]
    apply hg'
    rw [Trivialization.linearMapAt_apply,ite_eq_left hx.2]
    exact (map_ne_zero_iff (a.continuousLinearEquivAt ℝ x hx.2)
      (a.continuousLinearEquivAt ℝ x hx.2).injective).mpr hv

end Riemannian

variable {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

/-- Theorem 1.3 (2) with the geometric hypothesis that D = Y is a
smooth reduced curve, in the sense of ANNS III.2.7. Invoke the two
local results of Ueda for the fixed generator only. -/
theorem theorem_1_3_2_submanifold_v7
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (he : Nonempty (Line.onFlat h (Line.supportAnalytic A D) ho hc b 0 ≅ Line.onDivisor h hd 0)) :
    letI := h.charted
    letI := h.complex ∞
    letI : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
    letI : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
    letI := ChartedSpace.locallyCompactSpace (H 2) X
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    let g := Classical.choice (surface_metric (X := X))
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
    letI := EMetricSpace.toMetricSpace (fun x y : X =>
      isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
    let d := fun p => Metric.infDist p Y
    let T := Line.H0 (Line.comparisonModule h hd ho hc b 0)
    (∃ τ₀ : T, Line.Generates τ₀) ∧ Nonempty (Reference (F.frames.bundle h)) ∧
    ∀ τ₀ : T, Line.Generates τ₀ →
    (∀ k : ℕ, ¬ liftFails h hd ho hc b τ₀ k → liftFails h hd ho hc b τ₀ (k+1) →
      UedaUpper h hY.isClosed d (k+1) ∧ UedaLower h hY.isClosed d (k+1)) →
    ∀ H₀ : Reference (F.frames.bundle h),
      comparisonType h hd ho hc b τ₀ =
        sInf (curveExponents h Y hY.isClosed (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
  let : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let := ChartedSpace.locallyCompactSpace (H 2) X
  intro F Y g
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
  let := EMetricSpace.toMetricSpace (fun x y : X =>
    isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
  let : IsRiemannianManifold 𝓘(ℝ,H 2) X := ⟨fun _ _ => rfl⟩
  intro d T
  refine ⟨(Line.isomorphic_iff h hd ho hc b 0).mp (he.map fun e => e.symm),
    (F.frames.bundle h).exists_reference F.cover,?_⟩
  intro τ₀ hτ hu H₀
  have hne : D ≠ 0 := fun hz => hcY.nonempty.ne_empty ((Weil.support_empty D).mpr hz)
  exact theorem_1_3_2_local_v7 h hd hne hk hY hcY ho hc b τ₀ hτ H₀
    (smoothReduced_of_submanifold h F hY hred hs) hu

/-- The same infimum formula when the flat extension is constructed
from the fixed flat cocycle on the curve and a neighborhood retraction.
The isomorphism of its restriction with the divisor bundle is still
the one fixed in v7. -/
theorem theorem_1_3_2_of_retraction_v7
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (t : Ueda.Flat.Cocycle (fun i => (Subtype.val : supportOf A D → X) ⁻¹' W i))
    {N : Set X} (hN : IsOpen N) (hi : supportOf A D ⊆ N)
    (r : X → supportOf A D) (hr : ContinuousOn r N) (fix : ∀ y : supportOf A D, r y = y) :
    let extension := flatExtension ho hc t hN hi r hr fix
    let ho' := extension.isOpen
    let hc' := extension.covers
    let b := extension.transition
    Nonempty (Line.onFlat h (Line.supportAnalytic A D) ho' hc' b 0 ≅ Line.onDivisor h hd 0) →
    letI := h.charted
    letI := h.complex ∞
    letI : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
    letI : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
    letI := ChartedSpace.locallyCompactSpace (H 2) X
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    let g := Classical.choice (surface_metric (X := X))
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    letI := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
    letI := EMetricSpace.toMetricSpace (fun x y : X =>
      isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
    let d := fun p => Metric.infDist p Y
    let T := Line.H0 (Line.comparisonModule h hd ho' hc' b 0)
    (∃ τ₀ : T, Line.Generates τ₀) ∧ Nonempty (Reference (F.frames.bundle h)) ∧
    ∀ τ₀ : T, Line.Generates τ₀ →
    (∀ k : ℕ, ¬ liftFails h hd ho' hc' b τ₀ k → liftFails h hd ho' hc' b τ₀ (k+1) →
      UedaUpper h hY.isClosed d (k+1) ∧ UedaLower h hY.isClosed d (k+1)) →
    ∀ H₀ : Reference (F.frames.bundle h),
      comparisonType h hd ho' hc' b τ₀ =
        sInf (curveExponents h Y hY.isClosed (H₀.radius F.cover (F.frames.equations h))) := by
  intro extension ho' hc' b he
  exact theorem_1_3_2_submanifold_v7 h hd hred hs hk hY hcY ho' hc' b he

end DivisorNeighborhoods.VersionSeven
