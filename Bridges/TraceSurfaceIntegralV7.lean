module

public import ANNS.ChapterIII.ChernDivisorSymmetry
public import Bridges.TraceStokesV7

/-!
# Surface intersections in the volume charts

The chart density of the square of the normalized curvature includes the
factor 2². The Hermitian volume used to read the ANNS integral cancels on
each display. A partition on the two compact supports then compares the
integrals without identifying the two background measures.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry MeasureTheory TopologicalSpace Set
open HolBundle HolBundle.Presentation Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR.Pairing HodgeVolume Bidegree.WithFrame
open scoped TensorProduct Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5400

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {A : ComplexGeometry.Atlas X} {a : A.Pure 2}
    (G : Fundamental.Metric a) (L : HolBundle.Object A 1) (d : L.data.Metric)

/-- The normalized Chern square in the chart around x. -/
def surfaceDensity (a : A.Pure 2) (x : X) {U : Opens X} (F : L.data.Frame U) (z : H 2) : ℝ :=
  let D := L.data.display ⟨2,a.coord x⟩ (a.admitted x) F
  (2^2 * Bidegree.density 2
    (Bidegree.evaluate D.domain z (read (sameChart D) (ChernProduct.curvature d)) ^ 2)).re

omit [T2Space X] [SecondCountableTopology X] in
/-- The real part of the ANNS Hodge integrand on one display. -/
theorem surface_integral_chart (x : X) {U : Opens X} (F : L.data.Frame U)
    (χ : X → ℝ) (hc : Continuous χ) :
    let D := L.data.display ⟨2,a.coord x⟩ (a.admitted x) F
    tsupport χ ⊆ D.base →
    (∫ y, χ y * (Hodge.value G (wedge (ChernProduct.curvature d)
      (ChernProduct.curvature d)) y).re ∂dV G) =
    ∫ z in D.domain.carrier, χ ((a.coord x).symm z) * surfaceDensity L d a x F z := by
  intro D hs
  let α := wedge (ChernProduct.curvature d) (ChernProduct.curvature d)
  let f := fun y => χ y * (Hodge.value G α y).re
  have h0 (y : X) (hy : y ∉ D.base) : f y = 0 := by
    unfold f
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy),zero_mul]
  have hf : Continuous f := hc.mul (Complex.continuous_re.comp (Hodge.value_continuous G α))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (D.base : Set X))
    (fun y hy => congrArg Complex.ofReal (h0 y hy) |>.trans Complex.ofReal_zero)]
  refine (HodgeVolume.integral_subset G D.admitted D.base.isOpen.measurableSet D.source
    (Complex.continuous_ofReal.comp hf).stronglyMeasurable).trans ?_
  apply setIntegral_congr_fun D.domain.isOpen.measurableSet
  intro z hz
  have hv := Hodge.cancel_volume G α ⟨sameChart D,le_top⟩ hz
  let u : Local D.domain := read (sameChart D) (ChernProduct.curvature d)
  have ht : (factor G D.e z : ℂ) * Hodge.value G α (D.e.symm z) =
      2^2 * Bidegree.density 2 (Bidegree.evaluate D.domain z u ^ 2) := by
    rw [sq (Bidegree.evaluate D.domain z u)]
    exact hv.trans (congrArg (fun t : Bidegree.Alg 2 => (2:ℂ)^2 * Bidegree.density 2 t)
      (Bidegree.WithFrame.Connection.wedge_eval u u z))
  have e : factor G D.e z * (Hodge.value G α (D.e.symm z)).re = surfaceDensity L d a x F z := by
    have h := congrArg Complex.re ht
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    exact h
  change (factor G D.e z : ℂ) * ((χ (D.e.symm z) * (Hodge.value G α (D.e.symm z)).re : ℝ) : ℂ) =
    ((χ (D.e.symm z) * surfaceDensity L d a x F z : ℝ) : ℂ)
  rw [← Complex.ofReal_mul,mul_left_comm,e]


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    [SecondCountableTopology X] in
private theorem surface_compact_support
    (hd : d.chernReal ⊤ ∈ CurrentDR.Compact.smooth L.data 2) :
    HasCompactSupport (Hodge.value G (wedge (ChernProduct.curvature d)
      (ChernProduct.curvature d))) := by
  obtain ⟨K,hk,h⟩ := hd
  have hα : Hodge.Carried (L.data.asBase (d.chernReal ⊤)) K := carried_of_vanish hk.isClosed h
  have hβ := wedge_left hα (ChernProduct.inFrames L.data (ChernProduct.curvature d))
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro y hy
  by_contra hn
  exact hy ((ChernProduct.value_wedge G (d.chernReal ⊤) (ChernProduct.curvature d) y).symm.trans
    (Hodge.Carried.value_zero G hβ y hn))

private theorem partition_integral {Y : Type} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    {K : Set Y} (f : Y → ℝ) (hf : Continuous f) (hs : tsupport f ⊆ K)
    {I : Type} [Fintype I] (χ : I → Y → ℝ)
    (hc : ∀ i, Continuous (χ i)) (hk : ∀ i, HasCompactSupport (χ i))
    (he : ∀ x ∈ K, ∑ i, χ i x = 1) :
    (∫ y, f y ∂ν) = ∑ i, ∫ y, χ i y * f y ∂ν := by
  have hi (i : I) : Integrable (fun y => χ i y * f y) ν :=
    ((hc i).mul hf).integrable_of_hasCompactSupport
      ((hk i).of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.sum_mul]
  by_cases hy : y ∈ K
  · rw [he y hy,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy),mul_zero]


omit [SecondCountableTopology X] in
private theorem compare_compact_integrals (a : A.Pure 2)
    (ν μ : Measure X) [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (ht : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ χ : X → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ V →
        (∫ y, χ y * f y ∂ν) = ∫ y, χ y * g y ∂μ) :
    (∫ y, f y ∂ν) = ∫ y, g y ∂μ := by
  let := a.charted
  let := a.real ∞
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H 2) X
  choose V ho hm he using ht
  choose W hk hw hs using fun x => exists_compact_subset (ho x) (hm x)
  let K := tsupport f ∪ tsupport g
  have hK : IsCompact K := hfc.union hgc
  obtain ⟨s,hcov⟩ := hK.elim_finite_subcover (fun x => interior (W x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H 2) hK.isClosed
    (fun i : ↥s => interior (W i.val)) (fun _ => isOpen_interior) (by
      intro x hx
      obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩)
  have h₁ (i : ↥s) : Continuous (χ i : X → ℝ) := (χ i).contMDiff.continuous
  have h₂ (i : ↥s) : HasCompactSupport (χ i : X → ℝ) :=
    (hk i.val).of_isClosed_subset (isClosed_tsupport _) ((hχ i).trans interior_subset)
  have h₃ (x : X) (hx : x ∈ K) : ∑ i, χ i x = 1 :=
    χ.sum_finsupport' x hx (Finset.subset_univ _)
  rw [partition_integral ν f hf (show tsupport f ⊆ K from subset_union_left)
    (fun i => χ i) h₁ h₂ h₃,
    partition_integral μ g hg (show tsupport g ⊆ K from subset_union_right)
    (fun i => χ i) h₁ h₂ h₃]
  exact Finset.sum_congr rfl fun i _ =>
    he i.val (χ i) (h₁ i) (h₂ i) ((hχ i).trans (interior_subset.trans (hs i.val)))


variable {r : ℕ} [ChartedSpace (H 2) X] [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ,ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H 2) X} {b : H 2 ≃ₗ[ℂ] (Fin 2 → ℂ)}
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (m : Kahler.Model C (id : X → X) μ k b)

omit [SecondCountableTopology X] in
/-- Compare the ANNS intersection with the compactly supported integral
in the model, using the coefficient integral on each trivializing chart. -/
theorem surface_integral (v : m.B) (hd : d.chernReal ⊤ ∈ CurrentDR.Compact.smooth L.data 2)
    (hv : IsCompact (m.rep.support v))
    (hchart : ∀ x : X, ∃ (U : Opens X) (F : L.data.Frame U), x ∈ U ∧
      let D := L.data.display ⟨2,a.coord x⟩ (a.admitted x) F
      ∀ χ : X → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ D.base →
        (∫ y, χ y * m.coeff v y ∂μ) =
          ∫ z in D.domain.carrier, χ ((a.coord x).symm z) * surfaceDensity L d a x F z) :
    (ChernProduct.intersection G d d).re = m.rep.functional v := by
  let α := wedge (ChernProduct.curvature d) (ChernProduct.curvature d)
  have hc : HasCompactSupport (Hodge.value G α) := surface_compact_support G L d hd
  have hf := Hodge.value_continuous G α
  have hs : HasCompactSupport (fun x => (Hodge.value G α x).re) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro y hy h
    exact hy (congrArg Complex.re h)
  have hg : HasCompactSupport (m.coeff v) :=
    hv.of_isClosed_subset (isClosed_tsupport _) (m.support_coeff v)
  rw [m.integral v hv]
  refine (integral_re (hf.integrable_of_hasCompactSupport (μ := dV G) hc)).symm.trans ?_
  apply compare_compact_integrals a (dV G) μ _ _ (Complex.continuous_re.comp hf)
    (m.continuous v) hs hg
  intro x
  obtain ⟨U,F,hx,h⟩ := hchart x
  let D := L.data.display ⟨2,a.coord x⟩ (a.admitted x) F
  refine ⟨D.base,D.base.isOpen,⟨a.mem x,hx⟩,?_⟩
  intro χ hχ hk ht
  exact (surface_integral_chart G L d x F χ hχ ht).trans (h χ hχ hk ht).symm

end DivisorNeighborhoods.Trace
