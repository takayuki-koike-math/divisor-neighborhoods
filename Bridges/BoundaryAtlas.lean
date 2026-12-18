module

public import Bridges.SublevelChart
public import Bridges.OrientedDomain

/-!
# Refining a positive Kähler atlas for a regular level

Each local half-space is defined by t − u. The refined atlas is
compatible with the complex charts and with the original orientation.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler.Boundary
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Exterior OrientedAtlasIntegral
local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m n : ℕ} [TopologicalSpace X] [ChartedSpace (Box n) X]
    {c : A → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M} {u : M → ℝ} {t : ℝ}

omit [FiniteDimensional ℝ E] [ChartedSpace (Box n) X] in
theorem scalar_in_chart (U : Domain E c p) (hp : Continuous p) (hu : Regular E p u)
    (i : A) {y : Box n} (hy : y ∈ (c i).target) :
    let a := p ((c i).symm y)
    ContDiffAt ℝ ∞ (u ∘ p ∘ (c i).symm) y ∧
    fderiv ℝ (u ∘ p ∘ (c i).symm) y =
      (diff E u a).comp (fderiv ℝ (patch E p (c i) a) y) := by
  let x := (c i).symm y
  let e := chartAt E (p x)
  let g := patch E p (c i) (p x)
  have he : u ∘ p ∘ (c i).symm =ᶠ[𝓝 y] localFn E u (p x) ∘ g := by
    filter_upwards [(hp.continuousAt.comp (x := y) ((c i).continuousAt_symm hy)).eventually
      (e.open_source.eventually_mem (mem_chart_source E (p x)))] with z hz
    exact congrArg u (e.left_inv hz).symm
  have h₁ : ContDiffAt ℝ ∞ (localFn E u (p x)) (g y) := hu x
  have h₂ : ContDiffAt ℝ ∞ g y := U.smooth i y hy
  refine ⟨(h₁.comp y h₂).congr_of_eventuallyEq he,?_⟩
  rw [he.fderiv_eq,fderiv_comp y (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))]
  rfl

omit [FiniteDimensional ℝ E] [ChartedSpace (Box n) X] in
theorem rechart_at (U : Domain E c p) (hp : Continuous p) (hu : Regular E p u)
    (hd : 2*m = n+1) (hr : ∀ x, u (p x) = t → diff E u (p x) ≠ 0)
    (i : A) {x : X} (hx : x ∈ (c i).source) :
    ∃ R : Rechart (c i).target (u ∘ p ∘ (c i).symm) t, c i x ∈ R.e.source := by
  refine Rechart.exists_at hd (c i).open_target ((c i).map_source hx)
    (fun y hy => (scalar_in_chart U hp hu i hy).1.contDiffWithinAt) ?_
  intro ht he
  apply hr ((c i).symm (c i x)) ht
  rw [(scalar_in_chart U hp hu i ((c i).map_source hx)).2] at he
  ext v
  obtain ⟨w,rfl⟩ := (U.regular i _ ((c i).map_source hx)).2 v
  exact DFunLike.congr_fun he w

section Rechart
variable {i : A} {f : Box n → ℝ} (R : Rechart (c i).target f t)
    {y : Box n}

theorem smooth_trans [IsManifold 𝓘(ℝ,Box n) ∞ X] (C : OrientedCover c) :
    (c i).trans R.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,Box n) ∞ X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact R.smooth.contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas (C.smooth i)).mono inter_subset_left) inter_subset_right
  · exact (contMDiffOn_symm_of_mem_maximalAtlas (C.smooth i)).comp
      (R.inverse.contMDiffOn.mono inter_subset_left) inter_subset_right

omit [FiniteDimensional ℝ E] [ChartedSpace (Box n) X] in
theorem patch_deriv (U : Domain E c p) (hy : y ∈ ((c i).trans R.e).target) :
    let z := p ((c i).symm (R.e.symm y))
    fderiv ℝ (patch E p ((c i).trans R.e) z) y =
      (fderiv ℝ (patch E p (c i) z) (R.e.symm y)).comp (fderiv ℝ R.e.symm y) :=
  fderiv_comp y ((U.smooth i _ hy.2).differentiableAt (by simp))
    ((R.inverse.contDiffAt (R.e.open_target.mem_nhds hy.1)).differentiableAt (by simp))

omit [ChartedSpace (Box n) X] in
theorem volume_trans (U : Domain E c p) (a : X → Total E)
    (hy : y ∈ ((c i).trans R.e).target) :
    topIn p (fun _ : Unit => (c i).trans R.e) a () y =
      (fderiv ℝ R.e.symm y).det • topIn p c a i (R.e.symm y) := by
  let z := p ((c i).symm (R.e.symm y))
  let g := pull (fderiv ℝ (patch E p (c i) z) (R.e.symm y)) (a ((c i).symm (R.e.symm y)))
  have hb : (Pi.basisFun ℝ (Fin (n+1)) : Fin (n+1) → Box n) = frame n := by
    ext r l
    simp [Pi.basisFun_apply,frame]
  have H := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n+1)))
    (part (n+1) g).toAlternatingMap (fderiv ℝ R.e.symm y).toLinearMap
  rw [hb] at H
  change part (n+1) (pull (fderiv ℝ (patch E p ((c i).trans R.e) z) y)
    (a ((c i).symm (R.e.symm y)))) _ = _
  rw [patch_deriv R U hy,← pull_comp,part_pull]
  exact H

end Rechart

variable [IsManifold 𝓘(ℝ,Box n) ∞ X]

/-- A chart whose marked coordinate equals t − u also fixes the sign and
the scale of the normal covector in the boundary density. -/
def Marked (c : A → OpenPartialHomeomorph X (Box n)) (f : X → ℝ) (t : ℝ)
    (R : BoundaryDomainCharts c {x | f x ≤ t}) : Prop :=
  ∀ i y, y ∈ (c i).target → Side t (f ((c i).symm y)) y (R.kind i)

theorem refine_cover (U : Domain E c p) (C : OrientedCover c) (hp : Continuous p)
    (hu : Regular E p u) (hd : 2*m = n+1)
    (hr : ∀ x, u (p x) = t → diff E u (p x) ≠ 0) {a : X → Total E}
    (hv : ∀ i y, y ∈ (c i).target → 0 < (topIn p c a i y).re) :
    ∃ (d : X → OpenPartialHomeomorph X (Box n)) (_ : OrientedCover d)
      (_ : Domain E d p) (R : BoundaryDomainCharts d {x | u (p x) ≤ t}),
      Marked d (u ∘ p) t R ∧ ∀ i y, y ∈ (d i).target → 0 < (topIn p d a i y).re := by
  choose I hI using C.covers
  choose Q hQ using fun x => rechart_at U hp hu hd hr (I x) (hI x)
  let d := fun x => (c (I x)).trans (Q x).e
  have hs : ∀ i, d i ∈ IsManifold.maximalAtlas 𝓘(ℝ,Box n) ∞ X :=
    fun i => smooth_trans (Q i) C
  have hc : ∀ x, ∃ i, x ∈ (d i).source := fun x => ⟨x,hI x,hQ x⟩
  have V : Domain E d p := by
    constructor
    · intro i y hy
      exact (U.smooth (I i) _ hy.2).comp y
        ((Q i).inverse.contDiffAt ((Q i).e.open_target.mem_nhds hy.1))
    · intro i y hy
      unfold d
      erw [patch_deriv (Q i) U hy]
      have hi := (Q i).inverse_pos hy.1
      have hB : IsUnit (LinearMap.det (fderiv ℝ (Q i).e.symm y).toLinearMap) :=
        isUnit_iff_ne_zero.mpr hi.ne'
      have hbi : Function.Bijective (fderiv ℝ (Q i).e.symm y) := by
        convert (LinearMap.equivOfIsUnitDet hB).bijective using 1
        ext v j
        simp
      exact (U.regular (I i) _ hy.2).comp hbi
  have hvol (i : X) (y : Box n) (hy : y ∈ (d i).target) : 0 < (topIn p d a i y).re := by
    have hh : topIn p d a i y =
        (fderiv ℝ (Q i).e.symm y).det • topIn p c a (I i) ((Q i).e.symm y) :=
      volume_trans (Q i) U a hy
    rw [hh,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos ((Q i).inverse_pos hy.1) (hv (I i) _ hy.2)
  let R : BoundaryDomainCharts d {x | u (p x) ≤ t} :=
    ⟨fun i => (Q i).kind,fun i y hy => ((Q i).side y hy.1).sublevel⟩
  exact ⟨d,V.oriented hs hc hvol,V,R,fun i y hy => (Q i).side y hy.1,hvol⟩

end DivisorNeighborhoods.Kahler.Boundary
