module

public import Bridges.GrowthV7
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Adapted coordinates for the comparison of distances in Theorem 1.3 (2)

At a point of the reduced smooth curve, use the differential of the local
equation to complete it to holomorphic coordinates. The distance estimates
follow by restricting both sides of the chart. For the ambient Riemannian
distance, the path and segment bounds in Mathlib.Geometry.Manifold.Riemannian.Basic
are applied with two variable endpoints in one fixed coordinate neighborhood.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Set Filter Kahler
open scoped Topology Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

namespace Equations

/-- Complete the nonzero complex differential of a smooth local equation
to an invertible pair of differentials on a complex surface. -/
private theorem complete_differential (A : H 2 →L[ℂ] ℂ) (ha : A ≠ 0) :
    ∃ b : H 2 →L[ℂ] ℂ, (b.prod A).IsInvertible := by
  have hs : A.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    obtain ⟨v,hv⟩ : ∃ v, A v ≠ 0 := by
      by_contra! h
      exact ha (ContinuousLinearMap.ext h)
    intro z
    exact ⟨(z / A v) • v, by change A _ = z; rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩
  have hd : Module.finrank ℂ A.ker = Module.finrank ℂ ℂ := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [hs] at h
    simp [H] at h ⊢
    omega
  let B := ContinuousLinearEquiv.ofFinrankEq hd
  obtain ⟨P,hP⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  let b := B.toContinuousLinearMap.comp P
  let L := b.prod A
  have hi : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hav : A v = 0 := congrArg Prod.snd hv
    have hb : B (P v) = 0 := congrArg Prod.fst hv
    let u : A.ker := ⟨v,hav⟩
    have hp : P v = u := hP u
    rw [hp] at hb
    have hu : u = 0 := B.injective (hb.trans (map_zero B).symm)
    exact congrArg Subtype.val hu
  have hdim : Module.finrank ℂ (H 2) = Module.finrank ℂ (ℂ × ℂ) := by
    simp [H,Module.finrank_prod]
  have ht : L.range = ⊤ := LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (LinearMap.ker_eq_bot.mp hi))
  exact ⟨b,ContinuousLinearEquiv.ofBijective L hi ht,rfl⟩

/-- Use the complex inverse function theorem in the given surface chart.
Restrict both sides at once, so each change of coordinates is Lipschitz.
The smoothness argument follows ANNS I.8.1, here over ℂ. -/
private theorem adapted_coordinates {f : H 2 → ℂ} {a : H 2} {U : Set (H 2)}
    (ho : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℂ ∞ f U)
    (hr : fderiv ℂ f a ≠ 0) :
    ∃ e : OpenPartialHomeomorph (H 2) (ℂ × ℂ),
      a ∈ e.source ∧ e.source ⊆ U ∧ (∀ z, (e z).2 = f z) ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      ∃ K K' : ℝ≥0, LipschitzOnWith K e e.source ∧ LipschitzOnWith K' e.symm e.target := by
  obtain ⟨b,T,hT⟩ := complete_differential (fderiv ℂ f a) hr
  let g := fun z => (b z,f z)
  have hg : ContDiffOn ℂ ∞ g U := b.contDiff.contDiffOn.prodMk hf
  have hga := hg.contDiffAt (ho.mem_nhds ha)
  have hd : HasFDerivAt g (T : H 2 →L[ℂ] ℂ × ℂ) a := by
    rw [hT]
    exact b.hasFDerivAt.prodMk ((hf.contDiffAt (ho.mem_nhds ha)).differentiableAt
      (by simp)).hasFDerivAt
  let e := hga.toOpenPartialHomeomorph g hd (by simp)
  have he : a ∈ e.source := hga.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hreg : ∀ᶠ z in 𝓝 a, (fderiv ℂ g z).IsInvertible :=
    (hga.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨T,hd.fderiv.symm⟩)
  have hi : ContDiffAt ℂ ∞ e.symm (e a) := by
    apply e.contDiffAt_symm (e.map_source he) (f₀' := T)
    · rw [e.left_inv he]; exact hd
    · rw [e.left_inv he]; exact hga
  obtain ⟨K,V,hV,hK⟩ := (hga.hasStrictFDerivAt_fderiv (by simp)).exists_lipschitzOnWith
  obtain ⟨K',V',hV',hK'⟩ := (hi.hasStrictFDerivAt_fderiv (by simp)).exists_lipschitzOnWith
  obtain ⟨U',hsub,hopen,ha'⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds ha)
    (inter_mem hreg (inter_mem hV ((e.continuousAt he).preimage_mem_nhds hV'))))
  let r := e.restrOpen U' hopen
  have hs : r.source ⊆ U := fun _ hz => (hsub hz.2).1
  refine ⟨r,⟨he,ha'⟩,hs,fun _ => rfl,hg.mono hs,?_, K,K',?_,?_⟩
  · intro z hz
    have hx := r.map_target hz
    have hgz := hg.contDiffAt (ho.mem_nhds (hs hx))
    obtain ⟨S,hS⟩ := (hsub hx.2).2.1
    have hdz : HasFDerivAt r (S : H 2 →L[ℂ] ℂ × ℂ) (r.symm z) := by
      rw [hS]
      exact (hgz.differentiableAt (by simp)).hasFDerivAt
    exact (r.contDiffAt_symm hz hdz hgz).contDiffWithinAt
  · exact hK.mono (fun _ hz => (hsub hz.2).2.2.1)
  · refine hK'.mono ?_
    intro z hz
    have hv : r (r.symm z) ∈ V' := (hsub (r.map_target hz).2).2.2.2
    rwa [r.right_inv hz] at hv

variable {X : Type} [MetricSpace X] [ChartedSpace (H 2) X] {Y : Set X}
    {J : Type} {W : J → Set X} {L : Flat.LineCocycle (E := H 2) W}

/-- Local nonsingularity of the reduced divisor. It suffices to test a
single local equation at each point of the curve. -/
def SmoothReduced (D : Equations Y L) : Prop :=
  ∀ x ∈ Y, ∃ i, x ∈ W i ∧
    fderiv ℂ (D.w i ∘ (chartAt (H 2) x).symm) (chartAt (H 2) x x) ≠ 0

/-- The ambient distance is locally comparable to ordinary chart distance
along the curve. No local equation or choice of adapted coordinates enters. -/
def ChartDistance (Y : Set X) : Prop :=
  ∀ x ∈ Y, ∃ V ∈ 𝓝 x, ∃ K K' : ℝ≥0,
    LipschitzOnWith K (chartAt (H 2) x) V ∧
    LipschitzOnWith K' (chartAt (H 2) x).symm ((chartAt (H 2) x) '' V)

variable [IsManifold 𝓘(ℂ,H 2) ∞ X]

/-- Construct the charts used in the two-sided estimate of v7, line 1400. -/
theorem distanceCharts_of_smoothReduced (D : Equations Y L)
    (hreg : D.SmoothReduced) (hd : ChartDistance Y) : D.DistanceCharts := by
  intro x hx
  obtain ⟨i, hi, hr⟩ := hreg x hx
  obtain ⟨V, hV, K, K', hK, hK'⟩ := hd x hx
  obtain ⟨B, hB, ho, hb⟩ := mem_nhds_iff.mp (inter_mem ((L.isOpen i).mem_nhds hi) hV)
  let c := chartAt (H 2) x
  have hc : x ∈ c.source := mem_chart_source _ _
  let U := c.target ∩ c.symm ⁻¹' B
  have hu : IsOpen U := c.symm.isOpen_inter_preimage ho
  have hcx : c x ∈ U :=
    ⟨c.map_source hc,show c.symm (c x) ∈ B from (c.left_inv hc).symm ▸ hb⟩
  have hcf : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ,H 2) ∞ c c.source := contMDiffOn_chart
  have hci : ContMDiffOn 𝓘(ℂ,H 2) 𝓘(ℂ,H 2) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hf : ContDiffOn ℂ ∞ (D.w i ∘ c.symm) U :=
    ((D.hol i).comp (hci.mono (show U ⊆ c.target from inter_subset_left))
      (fun _ hz => (hB hz.2).1)).contDiffOn
  obtain ⟨e,he,hU,hw,hfwd,hinv,M,M',hM,hM'⟩ := adapted_coordinates hu hcx hf hr
  have hsource : (c.trans e).source ⊆ W i ∩ V := by
    intro z hz
    have h : c.symm (c z) ∈ B := (hU hz.2).2
    rw [c.left_inv hz.1] at h
    exact hB h
  have htarget : MapsTo e.symm (c.trans e).target (c '' V) := by
    intro z hz
    have h1 : e.symm z ∈ c.target := hz.2
    have h2 : c.symm (e.symm z) ∈ B := (hU (e.map_target hz.1)).2
    exact ⟨_, (hB h2).2, c.right_inv h1⟩
  refine ⟨i,c.trans e,⟨hc,he⟩,hsource.trans inter_subset_left,?_,?_,?_,M*K,K'*M',?_,?_⟩
  · exact hfwd.contMDiffOn.comp (hcf.mono inter_subset_left) (fun _ h => h.2)
  · exact hci.comp (hinv.contMDiffOn.mono inter_subset_left) (fun _ h => h.2)
  · intro z hz
    change (e (c z)).2 = _
    rw [hw,Function.comp_apply,c.left_inv hz.1]
  · exact hM.comp (hK.mono (hsource.trans inter_subset_right)) (fun _ h => h.2)
  · exact hK'.comp (hM'.mono inter_subset_left) htarget

end Equations

end DivisorNeighborhoods

namespace DivisorNeighborhoods.Equations
open ANNS.ChapterIII ComplexTangent Bundle _root_.Metric Set MeasureTheory Manifold Filter
open scoped ENNReal ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000

local notation "E" => H 2
local notation "Rmodel" => 𝓘(ℝ,E)
variable {M : Type} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace Rmodel x)]
  [IsManifold Rmodel 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace Rmodel x)]
  [IsRiemannianManifold Rmodel M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace

/-- Bound distances between two points in a fixed chart by using short
paths that remain inside the region of derivative control. -/
private theorem chart_lipschitz (x : M) :
    ∃ V ∈ 𝓝 x, ∃ C, LipschitzOnWith C (chartAt E x) V := by
  obtain ⟨C,hC,hb⟩ := eventually_eNorm_mfderiv_extChartAt_lt Rmodel x
  obtain ⟨r,hr,hsub⟩ := EMetric.mem_nhds_iff.mp (inter_mem (chart_source_mem_nhds E x) hb)
  have hr' : 0 < r / 2 := ENNReal.div_pos hr.ne' (by simp)
  have hr'' : 0 < r / 2 / 2 := ENNReal.div_pos hr'.ne' (by simp)
  refine ⟨eball x (r / 2 / 2),eball_mem_nhds _ hr'',C,?_⟩
  intro p hp q hq
  have hid := IsRiemannianManifold.out (I := Rmodel) (M := M)
  have hpq : edist p q < r / 2 := by
    apply (edist_triangle p x q).trans_lt
    rw [edist_comm x q]
    exact (ENNReal.add_lt_add (mem_eball.mp hp) (mem_eball.mp hq)).trans_eq
      (ENNReal.add_halves _)
  by_contra! hn
  have hc₀ : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have ht : riemannianEDist Rmodel p q < min (r / 2)
      (edist (chartAt E x p) (chartAt E x q) / C) := by
    rw [← hid]
    exact lt_min hpq ((ENNReal.lt_div_iff_mul_lt (.inl hc₀) (.inl ENNReal.coe_ne_top)).mpr
      (by rwa [mul_comm]))
  obtain ⟨γ,hp',hq',hs,hγ⟩ := exists_lt_of_riemannianEDist_lt ht
  have hstay : MapsTo γ (Icc 0 1) (eball x r) := by
    intro t ht'
    have hpt : edist p (γ t) ≤ pathELength Rmodel γ 0 1 := by
      rw [hid]
      exact (riemannianEDist_le_pathELength (hs.mono (Icc_subset_Icc_right ht'.2))
        hp' rfl ht'.1).trans (pathELength_mono le_rfl ht'.2)
    rw [mem_eball]
    apply (edist_triangle _ p _).trans_lt
    rw [edist_comm _ p]
    exact (ENNReal.add_lt_add (hpt.trans_lt (lt_of_lt_of_le hγ (min_le_left _ _)))
      ((mem_eball.mp hp).trans_le (ENNReal.half_le_self))).trans_eq (ENNReal.add_halves _)
  let σ := extChartAt Rmodel x ∘ γ
  have hσ : ContMDiffOn 𝓘(ℝ) Rmodel 1 σ (Icc 0 1) :=
    contMDiffOn_extChartAt.comp (I' := Rmodel) (t := (chartAt E x).source)
      hs (fun _ ht' => (hsub (hstay ht')).1)
  have hlen : edist (chartAt E x p) (chartAt E x q) ≤ C * pathELength Rmodel γ 0 1 := by
    have h0 : σ 0 = chartAt E x p := congrArg _ hp'
    have h1 : σ 1 = chartAt E x q := congrArg _ hq'
    rw [← h0,← h1,edist_comm,eDist_eq_eNorm_sub]
    apply (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hσ.contDiffOn zero_le_one).trans
    rw [pathELength_eq_lintegral_mfderivWithin_Icc,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht'
    have hcomp : mfderivWithin 𝓘(ℝ) Rmodel σ (Icc 0 1) t =
        (mfderiv Rmodel Rmodel (extChartAt Rmodel x) (γ t)) ∘L
          (mfderivWithin 𝓘(ℝ) Rmodel γ (Icc 0 1) t) := by
      apply mfderiv_comp_mfderivWithin
      · exact mdifferentiableAt_extChartAt (hsub (hstay ht')).1
      · exact hs.mdifferentiableOn one_ne_zero t ht'
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
        exact uniqueDiffOn_Icc zero_lt_one _ ht'
    rw [← fderivWithin_derivWithin]
    have he : ‖fderivWithin ℝ σ (Icc 0 1) t 1‖ₑ =
        ‖mfderivWithin 𝓘(ℝ) Rmodel σ (Icc 0 1) t 1‖ₑ := by
      rw [mfderivWithin_eq_fderivWithin]; rfl
    have ha : mfderivWithin 𝓘(ℝ) Rmodel σ (Icc 0 1) t 1 =
        mfderiv Rmodel Rmodel (extChartAt Rmodel x) (γ t) (mfderivWithin 𝓘(ℝ) Rmodel γ (Icc 0 1) t 1) :=
      congr($hcomp 1)
    rw [he,ha]
    apply (ContinuousLinearMap.le_opENorm _ _).trans
    gcongr
    exact (hsub (hstay ht')).2.le
  have hsmall := (ENNReal.lt_div_iff_mul_lt (.inl hc₀) (.inl ENNReal.coe_ne_top)).mp
    (lt_of_lt_of_le hγ (min_le_right _ _))
  rw [mul_comm] at hsmall
  exact hsmall.not_ge hlen

/-- The inverse chart sends a short line segment to a path with
Riemannian length bounded by a constant times the segment length. -/
private theorem inverse_lipschitz (x : M) :
    ∃ W ∈ 𝓝 (chartAt E x x), ∃ C, LipschitzOnWith C (chartAt E x).symm W := by
  obtain ⟨C,_,hb⟩ := eventually_eNorm_mfderivWithin_symm_extChartAt_lt Rmodel x
  obtain ⟨r,hr,hsub⟩ : ∃ r > 0, ball (extChartAt Rmodel x x) r ∩ range Rmodel ⊆
      (extChartAt Rmodel x).target ∩ {z |
        ‖mfderivWithin Rmodel Rmodel (extChartAt Rmodel x).symm (range Rmodel) z‖ₑ < C} :=
    Metric.mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin x) hb)
  refine ⟨ball (chartAt E x x) r,ball_mem_nhds _ hr,C,?_⟩
  intro p hp q hq
  let η := ContinuousAffineMap.lineMap (R := ℝ) p q
  let γ := (extChartAt Rmodel x).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ((extChartAt Rmodel x).target ∩ {z |
      ‖mfderivWithin Rmodel Rmodel (extChartAt Rmodel x).symm (range Rmodel) z‖ₑ < C}) := by
    simp only [← image_subset_iff,ContinuousAffineMap.coe_lineMap_eq,← segment_eq_image_lineMap,η]
    exact (((convex_ball _ _).inter (Rmodel).convex_range).segment_subset ⟨hp,⟨p,rfl⟩⟩
      ⟨hq,⟨q,rfl⟩⟩).trans hsub
  simp only [preimage_inter,subset_inter_iff] at hη
  have hs : ContMDiffOn 𝓘(ℝ) Rmodel 1 η (Icc 0 1) := η.contDiff.contDiffOn.contMDiffOn
  rw [IsRiemannianManifold.out (I := Rmodel)]
  have hlen : riemannianEDist Rmodel ((chartAt E x).symm p) ((chartAt E x).symm q) ≤
      pathELength Rmodel γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp hs hη.1
    · change (extChartAt Rmodel x).symm (η 0) = (extChartAt Rmodel x).symm p
      simp [η,ContinuousAffineMap.coe_lineMap_eq]
    · change (extChartAt Rmodel x).symm (η 1) = (extChartAt Rmodel x).symm q
      simp [η,ContinuousAffineMap.coe_lineMap_eq]
  apply hlen.trans
  rw [← lintegral_fderiv_lineMap_eq_edist,pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hcomp : mfderivWithin 𝓘(ℝ) Rmodel γ (Icc 0 1) t =
      (mfderivWithin Rmodel Rmodel (extChartAt Rmodel x).symm (range Rmodel) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ) Rmodel η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact hs.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one _ ht
  have ha : mfderivWithin 𝓘(ℝ) Rmodel γ (Icc 0 1) t 1 =
      mfderivWithin Rmodel Rmodel (extChartAt Rmodel x).symm (range Rmodel) (η t)
        (mfderivWithin 𝓘(ℝ) Rmodel η (Icc 0 1) t 1) := congr($hcomp 1)
  rw [ha]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hη.2 ht).le
  · rw [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

/-- The ambient metric hypothesis for distance comparison follows from
the Riemannian length definition of the distance. -/
theorem chartDistance_of_riemannian (Y : Set M) : ChartDistance Y := by
  intro x _
  obtain ⟨V,hV,C,hC⟩ := chart_lipschitz x
  obtain ⟨W,hW,K,hK⟩ := inverse_lipschitz x
  have hm := (chartAt E x).continuousAt (mem_chart_source _ x)
  exact ⟨_,inter_mem hV (hm.preimage_mem_nhds hW),C,K,
    hC.mono inter_subset_left, hK.mono (image_subset_iff.mpr inter_subset_right)⟩

end DivisorNeighborhoods.Equations

namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Bundle Lecture Lecture.WeilFrames Kahler Filter Set Asymptotics
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)

/-- Theorem 1.3 (2) for a smooth reduced equation on a surface.
A Riemannian distance is used for Ueda's two growth statements. Both the
adapted coordinates and all the distance comparisons are proved above. -/
theorem theorem_1_3_2_smooth_v7 (hne : D ≠ 0)
    (hk : HasKahlerNeighborhood h (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hcY : IsConnected (supportOf A D))
    {I : Type} {W : I → Set X} (ho : ∀ i, IsOpen (W i)) (hc : supportOf A D ⊆ ⋃ i, W i)
    (b : Ueda.Flat.Cocycle W)
    (τ₀ : Line.H0 (Line.comparisonModule h hd ho hc b 0)) (hτ : Line.Generates τ₀) :
    letI := h.charted
    letI := h.complex ∞
    letI : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
    letI : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    let d := fun p => Metric.infDist p Y
    let ℓ := comparisonType h hd ho hc b τ₀
    let Strict := strictNear h Y hY.isClosed
    ∀ H₀ : Reference (F.frames.bundle h),
    (F.frames.equations h).SmoothReduced →
    ∀ [Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,H 2) x)]
      [IsContinuousRiemannianBundle (H 2) (fun x : X => TangentSpace 𝓘(ℝ,H 2) x)]
      [IsRiemannianManifold 𝓘(ℝ,H 2) X],
    (ℓ ≠ ⊤ → Order.UedaExistence (punctured Y) d Strict ℓ.toReal) →
    (ℓ ≠ ⊤ → Order.UedaConstancy (punctured Y) d Strict ℓ.toReal) →
    ℓ = sInf (curveExponents h Y hY.isClosed (H₀.radius F.cover (F.frames.equations h))) := by
  let := h.charted
  let := h.complex ∞
  let : IsManifold 𝓘(ℝ,H 2) ∞ X := Gluing.real_manifold (H 2) X
  let : IsManifold 𝓘(ℝ,H 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  intro F Y d ℓ Strict H₀ hreg R hcont hr
  exact theorem_1_3_2_v7 h hd hne hk hY hcY ho hc b τ₀ hτ H₀
    ((F.frames.equations h).distanceCharts_of_smoothReduced hreg
      (Equations.chartDistance_of_riemannian Y))

end DivisorNeighborhoods.VersionSeven
