module

public import Bridges.CurveComparisonV7

/-!
# Local growth tests for Theorem 1.3 (2) in v7

Compare the transverse equations of the finite systems with distance by
means of the norm of the canonical section (lines 330–338 and 1400).
For the lower bound in lines 1404–1406 it suffices to apply the constancy
result of Ueda to smooth psh functions and obtain a single constant germ.
The two cited analytic results remain inputs in the finite case.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames Ueda Set Filter
open Bundle Kahler Assembly CurveEquations Asymptotics
open scoped Topology Manifold ContDiff ENat ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)

section Radius

variable [T2Space X] [SecondCountableTopology X] {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hY : IsCompact (supportOf A D))

include hred hY in
/-- In a transverse coordinate, the factor relating the reference norm
to the modulus of the coordinate extends continuously and positively
across the curve. Use divisibility from (4.6) and regularity at the center. -/
theorem transverse_radius (F : WeilFrames A D) {y : X} (hy : y ∈ supportOf A D) :
    letI := h.charted
    ∀ H₀ : Reference (F.frames.bundle h), ∀ a : Transverse (supportOf A D), y ∈ a.V →
    ∃ u : X → ℝ, ContinuousAt u y ∧ 0 < u y ∧
      ∀ᶠ z in 𝓝 y, H₀.radius F.cover (F.frames.equations h) z = u z * ‖a.f z‖ := by
  let := h.charted
  intro H₀ a ha
  obtain ⟨b,hb⟩ := transverse_factor h hred hY F hy (F.mem y) a ha
  have ho := ((F.frames.bundle h).isOpen y).mem_nhds (F.mem y)
  have hu := ((H₀.smooth y).continuousOn.continuousAt ho).sqrt
  refine ⟨fun z => √(H₀.r y z) * ‖b z‖,hu.mul hb.self_of_nhds.1.continuousAt.norm,
    mul_pos (Real.sqrt_pos.mpr (H₀.pos y y (F.mem y))) (norm_pos_iff.mpr hb.self_of_nhds.2.1),?_⟩
  filter_upwards [ho,hb] with z hz hbz
  rw [H₀.radius_formula F.cover (F.frames.equations h) hz,hbz.2.2,norm_div,
    mul_assoc,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hbz.2.1)]

variable [ConnectedSpace X]

include hred hs hY in
/-- Distance in the metric fixed for the two cited results, compared
to the reference norm of v7, line 1400. -/
theorem surfaceDistance_radius :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    let d := surfaceDistance h Y
    ∀ H₀ : Reference (F.frames.bundle h), Y.Nonempty →
    let r := H₀.radius F.cover (F.frames.equations h)
    (∀ᶠ p in punctured Y, 0 < r p) ∧ Tendsto d (punctured Y) (𝓝[>] 0) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ p in punctured Y, a * d p ≤ r p) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ p in punctured Y, a * r p ≤ d p) := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
  let : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  let := ChartedSpace.locallyCompactSpace (H 2) X
  let g := Classical.choice (surface_metric (X := X))
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,H 2) X
  let := EMetricSpace.toMetricSpace (fun x y : X =>
    isPreconnected_univ.edist_ne_top (mem_univ x) (mem_univ y))
  let : IsRiemannianManifold 𝓘(ℝ,H 2) X := ⟨fun _ _ => rfl⟩
  intro F Y d H₀ hn
  exact distance_comparison F.cover (F.frames.equations h) H₀ hY hn
    ((F.frames.equations h).distanceCharts_of_smoothReduced
      (smoothReduced_of_submanifold h F hY hred hs)
      (Equations.chartDistance_of_riemannian Y))

include hd hred hs hY in
/-- Compare *any* local defining equation used in the order condition
with distance. No comparability constants need be supplied with it. -/
theorem transverse_distance {y : X} (hy : y ∈ supportOf A D) :
    letI := h.charted
    let Y := supportOf A D
    let d := surfaceDistance h Y
    ∀ a : Transverse Y, y ∈ a.V →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z in 𝓝[Yᶜ] y,
      0 < d z ∧ c * d z ≤ ‖a.f z‖ ∧ C * ‖a.f z‖ ≤ d z := by
  let := h.charted
  let := h.complex ∞
  intro Y d a ha
  let F := WeilFrames.choose A hd
  let := ChartedSpace.locallyCompactSpace (H 2) X
  obtain ⟨H₀⟩ := (F.frames.bundle h).exists_reference F.cover
  obtain ⟨_,ht,⟨c,hc,hc'⟩,⟨C,hC,hC'⟩⟩ :=
    surfaceDistance_radius h hd hred hs hY H₀ ⟨y,hy⟩
  obtain ⟨u,hu,hu₀,he⟩ := transverse_radius h hred hY F hy H₀ a ha
  have hl : 𝓝[Yᶜ] y ≤ punctured Y := inf_le_inf (nhds_le_nhdsSet hy) le_rfl
  have hd₀ : ∀ᶠ z in punctured Y, 0 < d z := ht.eventually self_mem_nhdsWithin
  have hu₁ := hu.tendsto.eventually_const_lt (half_lt_self hu₀)
  have hu₂ := hu.tendsto.eventually_lt_const (lt_add_one (u y))
  refine ⟨c / (u y + 1),C * (u y / 2),by positivity,by positivity,?_⟩
  filter_upwards [hd₀.filter_mono hl,hc'.filter_mono hl,hC'.filter_mono hl,
    (he.and (hu₁.and hu₂)).filter_mono nhdsWithin_le_nhds] with z hz hcZ hCZ huZ
  rw [huZ.1] at hcZ hCZ
  refine ⟨hz,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < u y + 1),mul_comm ‖a.f z‖]
    exact hcZ.trans (mul_le_mul_of_nonneg_right huZ.2.2.le (norm_nonneg _))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right huZ.2.1.le (norm_nonneg _)) hC.le).trans hCZ

end Radius

section Growth

variable {Y : Set X} (hY : IsClosed Y) (m : ℕ)

/-- Ueda's existence input in a transverse coordinate at each point.
The potential is a single function on a punctured neighborhood of Y. -/
def UedaUpperTransverse : Prop :=
  letI := h.charted
  ∀ β : ℝ, (m : ℝ) < β →
    ∃ U : Set X, ∃ hU : IsOpen U, Y ⊆ U ∧
      let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
      letI := (Atlas.open_pure h P).charted
      let p := (Subtype.val : P → X)
      ∃ Φ : P → ℝ, ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ Φ ∧
        (∀ x, (complexHessian 2 Φ x).PosDef) ∧
        ∀ y ∈ Y, ∃ a : Transverse Y, y ∈ a.V ∧
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in comap p (𝓝 y),
            c * ‖a.f (p x)‖ ^ (-β) ≤ Φ x ∧ Φ x ≤ C * ‖a.f (p x)‖ ^ (-β)

/-- The part of Ueda's constancy result needed in lines 1404–1406.
Only smooth psh functions are tested. The global little-o hypothesis
is replaced by the corresponding local tests in transverse coordinates.
Constancy near one point suffices to contradict blow-up. -/
def UedaLowerTransverse : Prop :=
  letI := h.charted
  ∀ c : ℝ, 0 < c → c < (m : ℝ) →
    ∀ U : Set X, ∀ hU : IsOpen U, Y ⊆ U →
      let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
      letI := (Atlas.open_pure h P).charted
      let p := (Subtype.val : P → X)
      ∀ Φ : P → ℝ, ContMDiff 𝓘(ℝ,H 2) 𝓘(ℝ) ∞ Φ →
        Plurisubharmonic (Atlas.open_pure h P) Φ univ →
        (∀ y ∈ Y, ∀ a : Transverse Y, y ∈ a.V →
          Φ =o[comap p (𝓝 y)] (fun x => ‖a.f (p x)‖ ^ (-c))) →
        ∃ y ∈ Y, ∃ d : ℝ, ∀ᶠ x in comap p (𝓝 y), Φ x = d

private theorem approach {U : Set X} (hU : IsOpen U) (y : X) :
    let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY⟩
    let p := (Subtype.val : P → X)
    Tendsto p (comap p (𝓝 y)) (𝓝[Yᶜ] y) := by
  intro P p
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap,Eventually.of_forall fun x => x.property.2⟩

end Growth

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] {D : Weil.Divisor A.object}
    (hd : Weil.Effective D) (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D)) (hY : IsCompact (supportOf A D))

private theorem inverse_power_bounds {r d l L c C β φ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hl : 0 < l) (hL : 0 < L)
    (hβ : -β ≤ 0) (hd : 0 < d) (hl' : l * d ≤ r) (hL' : L * r ≤ d)
    (hφ : c * r ^ (-β) ≤ φ ∧ φ ≤ C * r ^ (-β)) :
    c / L ^ (-β) * d ^ (-β) ≤ φ ∧ φ ≤ C * l ^ (-β) * d ^ (-β) := by
  have hr := (mul_pos hl hd).trans_le hl'
  have h₁ := Real.rpow_le_rpow_of_nonpos (mul_pos hl hd) hl' hβ
  have h₂ := Real.rpow_le_rpow_of_nonpos (mul_pos hL hr) hL' hβ
  rw [Real.mul_rpow hl.le hd.le] at h₁
  rw [Real.mul_rpow hL.le hr.le] at h₂
  constructor
  · refine le_trans ?_ hφ.1
    rw [div_eq_mul_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (by positivity : 0 < L ^ (-β))).mpr h₂) hc.le
  rw [mul_assoc]
  exact hφ.2.trans (mul_le_mul_of_nonneg_left h₁ hC.le)

include hd hred hs in
/-- The two transverse bounds supply the distance bounds, with the
directions reversed for negative powers. -/
theorem UedaUpperTransverse.distance (m : ℕ)
    (hu : UedaUpperTransverse h hY.isClosed m) :
    UedaUpperLocal h hY.isClosed (surfaceDistance h (supportOf A D)) m := by
  let := h.charted
  intro β hβ
  obtain ⟨U,hU,hYU,Φ,hΦ,hpos,hg⟩ := hu β hβ
  refine ⟨U,hU,hYU,Φ,hΦ,hpos,?_⟩
  intro y hy
  obtain ⟨a,ha,c,C,hc,hC,hb⟩ := hg y hy
  obtain ⟨l,L,hl,hL,he⟩ := transverse_distance h hd hred hs hY hy a ha
  have hβ' : -β ≤ 0 := neg_nonpos.mpr ((Nat.cast_nonneg m).trans hβ.le)
  refine ⟨c / L ^ (-β),C * l ^ (-β),by positivity,by positivity,?_⟩
  filter_upwards [hb,(approach hY.isClosed hU y).eventually he] with x hx hz
  exact inverse_power_bounds hc hC hl hL hβ' hz.1 hz.2.1 hz.2.2 hx

include hd hred hs in
/-- The existence result in distance form supplies the transverse input.
Choose an equation from the system at the very order being tested. -/
theorem UedaUpperLocal.transverse {I : Type} {U : I → Set (supportOf A D)}
    {t : Ueda.Flat.Cocycle U} {m : ℕ} (ho : transverseOrder h (supportOf A D) t m)
    (hu : UedaUpperLocal h hY.isClosed (surfaceDistance h (supportOf A D)) m) :
    UedaUpperTransverse h hY.isClosed m := by
  let := h.charted
  obtain ⟨J,_,_,a,cover,_⟩ := ho
  intro β hβ
  obtain ⟨V,hV,hYV,Φ,hΦ,hpos,hg⟩ := hu β hβ
  refine ⟨V,hV,hYV,Φ,hΦ,hpos,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := cover ⟨y,hy⟩
  obtain ⟨c,C,hc,hC,hb⟩ := hg y hy
  obtain ⟨l,L,hl,hL,he⟩ := transverse_distance h hd hred hs hY hy (a j) hj
  have hβ' : -β ≤ 0 := neg_nonpos.mpr ((Nat.cast_nonneg m).trans hβ.le)
  refine ⟨a j,hj,c / l ^ (-β),C * L ^ (-β),by positivity,by positivity,?_⟩
  filter_upwards [hb,(approach hY.isClosed hV y).eventually he] with x hx hz
  exact inverse_power_bounds hc hC hL hl hβ' ((mul_pos hl hz.1).trans_le hz.2.1)
    hz.2.2 hz.2.1 hx

include hd hred hs in
/-- The distance form of Ueda's constancy result implies the local input.
For each ε, take the union of the local neighborhoods on which the
little-o estimate holds. The definition of 𝓝ˢ Y performs this union. -/
theorem UedaLowerLocal.transverse {I : Type} {U : I → Set (supportOf A D)}
    {t : Ueda.Flat.Cocycle U} {m : ℕ} (ho : transverseOrder h (supportOf A D) t m)
    (hn : (supportOf A D).Nonempty)
    (hl : UedaLowerLocal h hY.isClosed (surfaceDistance h (supportOf A D)) m) :
    UedaLowerTransverse h hY.isClosed m := by
  let := h.charted
  obtain ⟨J,_,_,a,cover,_⟩ := ho
  intro c hc hcm V hV hYV P p Φ _ hp he
  obtain ⟨y,hy⟩ := hn
  refine ⟨y,hy,hl c hc hcm V hV hYV Φ hp ?_ y hy⟩
  rw [isLittleO_iff]
  intro ε hε
  rw [eventually_comap,eventually_nhdsSet_iff_forall]
  intro z hz
  obtain ⟨j,hj⟩ := cover ⟨z,hz⟩
  obtain ⟨l,L,hℓ,hL,hcomp⟩ := transverse_distance h hd hred hs hY hz (a j) hj
  have hO : Order.power (fun w => ‖(a j).f w‖) c =O[𝓝[(supportOf A D)ᶜ] z]
      Order.power (surfaceDistance h (supportOf A D)) c :=
    Order.power_isBigO_of_bound hc.le (hcomp.mono fun _ hw => hw.1)
      ⟨l,hℓ,hcomp.mono fun _ hw => hw.2.1⟩
  have h := (he z hz (a j) hj).trans_isBigO (hO.comp_tendsto (approach hY.isClosed hV z))
  rw [← eventually_comap]
  exact (isLittleO_iff.mp h) hε

include hd hred hs in
/-- Apply the cited constancy result only to the smooth functions of
v7. A single constant germ contradicts divergence, since every open
neighborhood of a point of Y meets its complement. -/
theorem UedaLowerTransverse.le_of_admissible (m : ℕ)
    (hl : UedaLowerTransverse h hY.isClosed m)
    (hn : (supportOf A D).Nonempty) {β : ℝ}
    (hadm : Order.Admissible (punctured (supportOf A D)) (surfaceDistance h (supportOf A D))
      (strictNear h (supportOf A D) hY.isClosed) β) : (m : ℝ) ≤ β := by
  let := h.charted
  let := h.complex ∞
  let F := WeilFrames.choose A hd
  let Y := supportOf A D
  let d := surfaceDistance h Y
  let := ChartedSpace.locallyCompactSpace (H 2) X
  obtain ⟨H₀⟩ := (F.frames.bundle h).exists_reference F.cover
  have ht := (surfaceDistance_radius h hd hred hs hY H₀ hn).2.1
  by_contra! hβm
  obtain ⟨hβ,Φ,⟨U,hU,hYU,hΦ,hpos⟩,htop,hbig⟩ := hadm
  obtain ⟨c,hbc,hcm,he⟩ := Order.intermediate_exponent ht hβm hbig
  let P : TopologicalSpace.Opens X := ⟨U \ Y,hU.sdiff hY.isClosed⟩
  let p := (Subtype.val : P → X)
  let g := Atlas.open_pure h P
  let := g.charted
  have hp : Plurisubharmonic g (Φ ∘ p) univ := by
    have hpsh : SmoothPsh (H 2) (Φ ∘ p) univ :=
      (psh_iff isOpen_univ).mpr ⟨hΦ.contMDiffOn,fun x _ => (hpos x).posSemidef⟩
    intro S hS γ hdγ hγ
    exact ((smooth_psh_iff g isOpen_univ).mp hpsh).2 hS γ hdγ hγ
  have localSmall (y : X) (hy : y ∈ Y) (a : Transverse Y) (ha : y ∈ a.V) :
      (Φ ∘ p) =o[comap p (𝓝 y)] (fun x => ‖a.f (p x)‖ ^ (-c)) := by
    obtain ⟨l,L,hℓ,hL,hcomp⟩ := transverse_distance h hd hred hs hY hy a ha
    have hle : 𝓝[Yᶜ] y ≤ punctured Y := inf_le_inf (nhds_le_nhdsSet hy) le_rfl
    have hO : Order.power d c =O[𝓝[Yᶜ] y] Order.power (fun z => ‖a.f z‖) c :=
      Order.power_isBigO_of_bound (hβ.trans hbc).le
        (hcomp.mono fun _ hz => (mul_pos hℓ hz.1).trans_le hz.2.1)
        ⟨L,hL,hcomp.mono fun _ hz => hz.2.2⟩
    exact ((he.mono hle).trans_isBigO hO).comp_tendsto (approach hY.isClosed hU y)
  obtain ⟨y,hy,q,hq⟩ := hl c (hβ.trans hbc) hcm U hU hYU (Φ ∘ p) hΦ hp localSmall
  have hb := htop.eventually (eventually_gt_atTop q)
  rw [punctured,eventually_inf_principal,eventually_nhdsSet_iff_forall] at hb
  rw [eventually_comap] at hq
  have hi : y ∈ interior Y := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hb y hy,hU.eventually_mem (hYU hy),hq] with z hz hzu hzq
    by_contra hzy
    exact (hz hzy).ne' (hzq ⟨z,hzu,hzy⟩ rfl)
  rw [show interior Y = ∅ from F.frames.empty_interior] at hi
  exact hi

include hred hs in
/-- Theorem 1.3 (2) for the fixed flat extension and generator in v7.
The two analytic inputs use the same finite order of transverse systems.
The comparisons with the surface distance and with every smooth reference
metric, the intermediate exponent and the infinite-type case are internal. -/
theorem theorem_1_3_2_growth_v7
    (hk : HasKahlerNeighborhood h (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    letI := h.charted
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    let t := Line.reduce Y b
    let order := transverseOrder h Y t
    let ℓ := transverseType h Y t
    (∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaUpperTransverse h hY.isClosed (k+1)) →
    (∀ k : ℕ, order (k+1) → ¬ order (k+2) → UedaLowerTransverse h hY.isClosed (k+1)) →
    ∀ H₀ : Reference (F.frames.bundle h),
      (ℓ : ℝ≥0∞) = sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  intro F Y t order ℓ upper lower H₀
  obtain ⟨lift,eq⟩ := (theorem_1_3_2_fixed_v7 h hd hred hs hY hk hcY ho hc b τ₀ hτ).1 τ₀ hτ
  change comparisonType h hd ho hc b τ₀ = (ℓ : ℝ≥0∞) at eq
  rw [← eq]
  by_cases htop : comparisonType h hd ho hc b τ₀ = ⊤
  · have hne : D ≠ 0 := fun hz => hcY.nonempty.ne_empty ((Weil.support_empty D).mpr hz)
    have hi := (comparisonType_eq_top h hd ho hc b τ₀).mp htop
    rw [curveExponents_empty h hd ho hc b τ₀ hne hk hY hcY hτ hi H₀,sInf_empty]
    exact htop
  obtain ⟨k,hk'⟩ := finite_comparison_succ h hd ho hc b τ₀ hτ htop
  have e := (curveType_iff_lifts h hd ho hc b τ₀ hτ ((k+1 : ℕ) : ℕ∞)).mp
    (by rwa [ENat.toENNReal_coe])
  have h₁ : order (k+1) := (lift k).mpr ((e k).mp
    (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)))
  have h₂ : ¬ order (k+2) := fun how => (lt_irrefl _) ((e (k+1)).mpr ((lift (k+1)).mp how))
  let d := surfaceDistance h Y
  have hn (z : X) : 0 ≤ d z := by
    unfold d surfaceDistance
    have le (g : PseudoMetricSpace X) : 0 ≤ @Metric.infDist X g z Y :=
      @Metric.infDist_nonneg X g _ _
    exact le _
  obtain ⟨hr,ht,hlo,hhi⟩ := surfaceDistance_radius h hd hred hs hY H₀ hcY.nonempty
  have hd₀ : ∀ᶠ x in punctured Y, 0 < d x := ht.eventually self_mem_nhdsWithin
  have hu := UedaUpperTransverse.distance h hd hred hs hY (k+1) (upper k h₁ h₂)
  have hu' := UedaUpper.toOrder h hY.isClosed d (k+1) hn
    (hu.uniform h hY.isClosed d (k+1) hY hn)
  have hℓ : ((k+1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k+1 : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_natCast]
  rw [hk',hℓ,curveExponents_eq,Order.exponents_eq_of_comparable _ hr hd₀ hlo hhi]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨β,hβ,rfl⟩
    exact ENNReal.ofReal_le_ofReal (UedaLowerTransverse.le_of_admissible h hd hred hs hY
      (k+1) (lower k h₁ h₂) hcY.nonempty hβ)
  have hlim : Tendsto ENNReal.ofReal (𝓝[>] ((k+1 : ℕ) : ℝ))
      (𝓝 (ENNReal.ofReal ((k+1 : ℕ) : ℝ))) := ENNReal.continuous_ofReal.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact sInf_le ⟨β,Order.admissible_of_gt ht (Nat.cast_nonneg _) hu' hβ,rfl⟩

end DivisorNeighborhoods.VersionSeven
