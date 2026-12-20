module

public import Bridges.CenteredBounds
public import Bridges.LectureCovariant
public import Bridges.LectureBorel
public import Bridges.UniqueVolume

/-!
# The Kähler measure in an ordinary surface chart

Use the real coordinates of a Lebesgue frame on each complex chart.
Their orientation is detected by the top power of the Kähler form.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface
open ANNS.ChapterIII ComplexTangent Filter Set MeasureTheory
open Exterior Kahler Lecture
open scoped Topology Manifold ContDiff ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] (k : Kahler.Background (H 2) X)

private def boxChart (T : Box 3 ≃L[ℝ] H 2) (x : X) : OpenPartialHomeomorph X (Box 3) :=
  (chartAt (H 2) x).trans T.symm.toHomeomorph.toOpenPartialHomeomorph

section Charts

variable (T : Box 3 ≃L[ℝ] H 2) (x : X) {y : Box 3}

omit [IsManifold 𝓘(ℂ,H 2) ∞ X] in
private theorem chart_target :
    (boxChart T x).target = T ⁻¹' (chartAt (H 2) x).target := by
  ext y
  exact and_iff_right (mem_univ _)

omit [IsManifold 𝓘(ℂ,H 2) ∞ X] in
private theorem chart_source :
    (boxChart T x).source = (chartAt (H 2) x).source := by
  ext w
  exact and_iff_left (mem_univ _)

private theorem patch_smooth (hy : y ∈ (boxChart T x).target)
    {w : X} (hw : (boxChart T x).symm y ∈ (chartAt (H 2) w).source) :
    ContDiffAt ℝ ∞ (Kahler.patch (H 2) id (boxChart T x) w) y := by
  let e := chartAt (H 2) x
  have hz : T y ∈ e.target := hy.2
  have ha : AnalyticAt ℂ (chartAt (H 2) w ∘ e.symm) (T y) := by
    have h := Gluing.analytic_change (e.map_target hz) hw
    rw [show chartAt (H 2) x (e.symm (T y)) = T y from e.right_inv hz] at h
    exact h
  exact ha.restrictScalars.contDiffAt.comp y T.contDiff.contDiffAt

private theorem patch_factor (hy : y ∈ (boxChart T x).target) :
    T.toContinuousLinearMap =
      (change (H 2) ((boxChart T x).symm y) x).comp
        (fderiv ℝ (Kahler.patch (H 2) id (boxChart T x) ((boxChart T x).symm y)) y) := by
  have he : Kahler.patch (H 2) id (boxChart T x) x =ᶠ[𝓝 y] T := by
    filter_upwards [(boxChart T x).open_target.mem_nhds hy] with z hz
    exact (chartAt (H 2) x).right_inv (show T z ∈ _ from hz.2)
  rw [← T.hasFDerivAt.fderiv,← he.fderiv_eq]
  exact Domain.patch_change (c := boxChart T) continuous_id x hy
    (patch_smooth T x hy (mem_chart_source (H 2) _)) ((chartAt (H 2) x).map_target hy.2)

private theorem boxDomain : Kahler.Domain (H 2) (boxChart T) (id : X → X) where
  smooth x _ hy := patch_smooth T x hy (mem_chart_source (H 2) _)
  regular x y hy := by
    let w := (boxChart T x).symm y
    let F := fderiv ℝ (Kahler.patch (H 2) id (boxChart T x) w) y
    have hi : Function.Injective F := by
      intro u v he
      apply T.injective
      change T.toContinuousLinearMap u = T.toContinuousLinearMap v
      rw [patch_factor T x hy,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he]
    exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := F.toLinearMap) T.toLinearEquiv.finrank_eq).mp hi⟩

private theorem top_eq (hy : y ∈ (boxChart T x).target) :
    topIn id (boxChart T) (volumeField k id 2) x y =
      part 4 (divided (put (k.coeff x ((chartAt (H 2) x).symm (T y)))) 2)
        (T ∘ ANNS.BoxFormStokes.frame 3) := by
  let w := (boxChart T x).symm y
  let F := fderiv ℝ (Kahler.patch (H 2) id (boxChart T x) w) y
  let L := change (H 2) w x
  have hw : w ∈ (chartAt (H 2) x).source := (chartAt (H 2) x).map_target hy.2
  have ht : background k id w = pull L (put (k.coeff x w)) := by
    rw [background,id_eq,k.transport w x hw,pull_put]
  have hr : volumeField k id 2 w = pull L (divided (put (k.coeff x w)) 2) := by
    rw [volumeField,ht,divided,divided,map_smul,map_pow]
  change part (3+1) (pull F (volumeField k id 2 w)) (ANNS.BoxFormStokes.frame 3) = _
  rw [hr,pull_comp,← patch_factor T x hy,part_pull]
  rfl

private theorem chart_pos {w : X} (hw : w ∈ (chartAt (H 2) x).source) :
    Positive (k.coeff x w) := by
  let F := change (H 2) w x
  have he (u v : H 2) : k.coeff w w ![u,v] = k.coeff x w ![F u,F v] := by
    rw [k.transport w x hw,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u v
    obtain ⟨p,rfl⟩ := change_surjective hw u
    obtain ⟨q,rfl⟩ := change_surjective hw v
    exact (congrArg Complex.im (he p q).symm).trans ((k.pos w).real p q)
  · intro u v
    obtain ⟨p,rfl⟩ := change_surjective hw u
    obtain ⟨q,rfl⟩ := change_surjective hw v
    rw [← Background.change_I hw,← Background.change_I hw]
    exact (he _ _).symm.trans (((k.pos w).invariant p q).trans (he p q))
  · intro v hv
    obtain ⟨p,rfl⟩ := change_surjective hw v
    rw [← Background.line_transport hw _ _ (k.transport w x hw)]
    exact (k.pos w).pos p (fun h => hv (by rw [h,map_zero]))

private theorem top_pos (ht : LebesgueFrame T) (hy : y ∈ (boxChart T x).target) :
    0 < topIn id (boxChart T) (volumeField k id 2) x y := by
  have hw := chart_pos k x ((chartAt (H 2) x).map_target (show T y ∈ _ from hy.2))
  rw [top_eq k T x hy,← covariant_recover hw.toReal11]
  have h := ht.metric (fun _ => covariant (k.coeff x ((chartAt (H 2) x).symm (T y))))
    (z := 0) (covariant_pos hw)
  rw [h]
  exact mul_pos (pow_pos (by norm_num : (0 : ℂ) < 2) _) (covariant_pos hw).det_pos

private theorem box_continuous (hk : k.IsKahler) (ht : LebesgueFrame T) :
    ∀ x, ContinuousOn (topIn id (boxChart T) (volumeField k id 2) x) (boxChart T x).target := by
  let d := boxChart (X := X) T
  have hc (x : X) : x ∈ (d x).source := ⟨mem_chart_source _ x,mem_univ _⟩
  let : ChartedSpace (Box 3) X := ⟨range d,d,hc,fun x => mem_range_self x⟩
  have hman : IsManifold 𝓘(ℝ,Box 3) ∞ X := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ y hy
    have hj : (d i).symm y ∈ (chartAt (H 2) j).source := hy.1.2.1
    exact (T.symm.contDiff.contDiffAt.comp y (patch_smooth T i hy.1.1 hj)).contDiffWithinAt
  have hs (i : X) : d i ∈ IsManifold.maximalAtlas 𝓘(ℝ,Box 3) ∞ X :=
    IsManifold.subset_maximalAtlas (show d i ∈ range d from mem_range_self i)
  have V : Kahler.Domain (H 2) d (id : X → X) := boxDomain T
  have D := V.oriented hs (fun x => ⟨x,hc x⟩) (a := volumeField k id 2)
    (fun i _ hy => (Complex.pos_iff.mp (top_pos k T i ht hy)).1)
  exact V.continuous_volume D continuous_id hk 2

end Charts

variable [ChartedSpace (Box 3) X] [IsManifold 𝓘(ℝ,Box 3) ∞ X]
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {I : Type}
    {c : I → OpenPartialHomeomorph X (Box 3)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (N : Kahler.Domain (H 2) c (id : X → X)) (hk : k.IsKahler)
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (hv : N.HasVolume C k μ)

include hk hv in
/-- Compact tests supported in an ordinary complex chart may be integrated
against the top power read in a Lebesgue frame. -/
theorem integral_chart (x : X) (χ : X → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (chartAt (H 2) x).source)
    (T : Box 3 ≃L[ℝ] H 2) (ht : LebesgueFrame T) :
    let e := chartAt (H 2) x
    (∫ y, χ y ∂μ) = ∫ z in e.target, χ (e.symm z) *
      (part 4 (divided (put (k.coeff x (e.symm z))) 2) (T ∘ ANNS.BoxFormStokes.frame 3)).re := by
  intro e
  have hd : 2 * Module.finrank ℂ (H 2) = 3+1 := by rw [dimension]
  have hi := N.charts C hd hv
  have hj := N.volume_pos C hd continuous_id hk hv
  rw [dimension] at hi hj
  have hvol := VolumeCharts.transport C N (boxDomain T) hi (N.continuous_volume C continuous_id hk _)
    (box_continuous k T hk ht) hj (fun i _ hy => (Complex.pos_iff.mp (top_pos k T i ht hy)).1)
  let u : X → ℂ := fun y => χ y
  have hu : tsupport u ⊆ tsupport χ := closure_mono fun y hy hz => hy (by simp [u,hz])
  have h := hvol x u (Complex.continuous_ofReal.comp hχ)
    (hc.of_isClosed_subset (isClosed_tsupport u) hu) (by rw [chart_source]; exact hu.trans hs)
  let f (z : H 2) := χ (e.symm z) *
    (part 4 (divided (put (k.coeff x (e.symm z))) 2) (T ∘ ANNS.BoxFormStokes.frame 3)).re
  change (∫ y, χ y ∂μ) = ∫ z in (chartAt (H 2) x).target, f z
  rw [← ht.1.setIntegral_preimage_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding f,
    ← chart_target T x]
  apply Complex.ofReal_injective
  refine (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := χ)).symm.trans
    (h.trans (Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (boxChart T x).target)
      (f := fun y => f (T y)))))
  apply setIntegral_congr_fun (boxChart T x).open_target.measurableSet
  intro y hy
  have hr := Complex.pos_iff.mp (top_pos k T x ht hy)
  have he : ((topIn id (boxChart T) (volumeField k id 2) x y).re : ℂ) =
      topIn id (boxChart T) (volumeField k id 2) x y := Complex.ext rfl hr.2
  change _ = (↑(χ (e.symm (T y)) * (part 4 (divided (put (k.coeff x (e.symm (T y)))) 2)
    (T ∘ ANNS.BoxFormStokes.frame 3)).re) : ℂ)
  rw [Complex.ofReal_mul,← top_eq k T x hy,he]
  rfl

end DivisorNeighborhoods.Trace.Surface
