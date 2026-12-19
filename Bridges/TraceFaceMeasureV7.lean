module

public import Bridges.BoundaryZero
public import Bridges.SublevelMeasure

/-!
# Surface measure on the regular sublevels of Lemma 2.3

Use the same nonnegative chart partition in the ANNS face integrals
for d and dᶜ. The transverse coordinate on each face is t − ρ.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Faces
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory TopologicalSpace
open ANNS.OrientedAtlasIntegral ANNS.ManifoldExteriorDerivative Kahler.Boundary
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

local notation "Box" => ANNS.BoxFormStokes.Model

variable {n : ℕ}

private theorem face_integral (i : Fin (n+1)) (η : Box n → Form n)
    {U K : Set (Box n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hη : ContDiffOn ℝ ∞ η U) (hs : ∀ x ∈ U, x ∉ K → η x = 0) :
    let D := {y : Fin n → ℝ | i.insertNth 0 y ∈ U}
    let F := fun y : Fin n → ℝ => -faceCoefficient n i (η (i.insertNth 0 y))
    IntegrableOn (fun y => (F y).re) D ∧
      ((DomainChartKind.boundary i).boundaryIntegral U η).re = ∫ y in D, (F y).re := by
  intro D F
  let h : (Fin n → ℝ) → Box n := fun y => i.insertNth 0 y
  have hh : Continuous h := (faceMap_smooth n i 0).continuous
  have ho : IsOpen D := hU.preimage hh
  have hc : ContinuousOn F D :=
    ((faceCoefficient n i).continuous.comp_continuousOn
      (hη.continuousOn.comp hh.continuousOn (fun _ hx => hx))).neg
  let r : Box n → (Fin n → ℝ) := fun y => i.removeNth y
  have hr : Continuous r := continuous_pi fun j => continuous_apply (i.succAbove j)
  have hsub : r '' (K ∩ {y | y i = 0}) ⊆ D := by
    rintro _ ⟨y,⟨hy,he⟩,rfl⟩
    change y i = 0 at he
    change i.insertNth 0 (i.removeNth y) ∈ U
    rw [← he,Fin.insertNth_removeNth,Function.update_eq_self]
    exact hKU hy
  have hk : IsCompact (r '' (K ∩ {y | y i = 0})) :=
    (hK.inter_right (isClosed_eq (continuous_apply i) continuous_const)).image hr
  have hint : IntegrableOn F D := by
    apply ((hc.mono hsub).integrableOn_compact hk).of_forall_sdiff_eq_zero ho.measurableSet
    intro y hy
    have he : h y ∉ K := fun hK' => hy.2
      ⟨h y,⟨hK',Fin.insertNth_apply_same _ _ _⟩,Fin.removeNth_insertNth _ _ _⟩
    simp [F,hs _ hy.1 he]
  refine ⟨hint.re,?_⟩
  refine Eq.trans ?_ (integral_re hint).symm
  simp only [F,integral_neg,DomainChartKind.boundaryIntegral]
  rfl

variable {X A : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Box n) X] {c : A → OpenPartialHomeomorph X (Box n)}

def chartMeasure (e : OpenPartialHomeomorph X (Box n)) (w : X → ℝ)
    (v : Box n → ℂ) (kind : DomainChartKind n) : Measure X :=
  match kind with
  | .boundary i =>
    let h : (Fin n → ℝ) → Box n := fun y => i.insertNth 0 y
    ((volume.restrict (h ⁻¹' e.target)).withDensity
      (fun y => ENNReal.ofReal (w (e.symm (h y)) * (v (h y)).re))).map (e.symm ∘ h)
  | _ => 0

private theorem chart_formula (e : OpenPartialHomeomorph X (Box n)) (w : X → ℝ)
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hs : tsupport w ⊆ e.source)
    (hk : HasCompactSupport w) {v : Box n → ℂ} (hv : ContinuousOn v e.target)
    (hpos : ∀ y ∈ e.target, 0 ≤ (v y).re)
    (η : Section (E := Box n) (M := X) n)
    (hη : ContDiffOn ℝ ∞ (coordinate e (weightedSection w η)) e.target)
    (g : X → ℝ) (hg : Measurable g) (kind : DomainChartKind n)
    (he : ∀ i, kind = .boundary i → ∀ y ∈ e.target, y i = 0 →
      face e η i y = (v y).re * g (e.symm y)) :
    Integrable g (chartMeasure e w v kind) ∧
    (kind.boundaryIntegral e.target (coordinate e (weightedSection w η))).re =
      ∫ x, g x ∂chartMeasure e w v kind := by
  cases kind with
  | inside | outside => simp [chartMeasure,DomainChartKind.boundaryIntegral]
  | boundary i =>
    let K : Compacts X := ⟨tsupport w,hk⟩
    have hz : ∀ x ∉ K, weightedSection w η x = 0 := by
      intro x hx
      change w x • η x = 0
      rw [image_eq_zero_of_notMem_tsupport hx]
      ext z
      simp
    obtain ⟨hi,hI⟩ := face_integral i _ e.open_target
      (coordinateCarrier e K hs).isCompact (coordinateCarrier_subset e K hs) hη
      (fun _ => coordinate_zero_outside_carrier e _ K hs hz)
    let h : (Fin n → ℝ) → Box n := fun y => i.insertNth 0 y
    let D := h ⁻¹' e.target
    let p := e.symm ∘ h
    let a := fun y => ENNReal.ofReal (w (p y) * (v (h y)).re)
    let ν := volume.restrict D
    have hc : Continuous h := (faceMap_smooth n i 0).continuous
    have ho : IsOpen D := e.open_target.preimage hc
    have hpc : ContinuousOn p D := e.continuousOn_symm.comp hc.continuousOn (fun _ hx => hx)
    have ha : AEMeasurable a ν :=
      ((hw.comp_continuousOn hpc).mul
        (Complex.continuous_re.comp_continuousOn
          (hv.comp hc.continuousOn (fun _ hx => hx)))).aemeasurable ho.measurableSet |>.ennreal_ofReal
    have ht : ∀ᵐ y ∂ν, a y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hm : AEMeasurable p (ν.withDensity a) :=
      (hpc.aemeasurable ho.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
    have heq : (fun y => face e (weightedSection w η) i (h y)) =ᵐ[ν]
        fun y => (a y).toReal • (g ∘ p) y := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
      have hy' : h y ∈ e.target := hy
      rw [face_weight,he i rfl _ hy' (Fin.insertNth_apply_same _ _ _)]
      unfold a
      rw [ENNReal.toReal_ofReal (mul_nonneg (hp _) (hpos _ hy')),smul_eq_mul,mul_assoc]
      rfl
    change Integrable g ((ν.withDensity a).map p) ∧
      _ = ∫ x, g x ∂(ν.withDensity a).map p
    rw [integrable_map_measure hg.aestronglyMeasurable hm,
      integrable_withDensity_iff_integrable_smul₀' ha ht,integral_map hm hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ ha ht]
    exact ⟨hi.congr heq,hI.trans (integral_congr_ae heq)⟩

variable [IsManifold 𝓘(ℝ,Box n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {Y : Set X} (R : BoundaryDomainCharts c Y) (C : OrientedCover c)

/-- Push forward the nonnegative, weighted face measures and sum over
the chart partition. The resulting measure is independent of the test
form being integrated. -/
theorem exists_measure (K : Compacts X) {v : A → Box n → ℂ}
    (hv : ∀ j, ContinuousOn (v j) (c j).target)
    (hpos : ∀ j y, y ∈ (c j).target → 0 ≤ (v j y).re) :
    ∃ σ : Measure X, ∀ (η : Section (E := Box n) (M := X) n),
      (∀ j, ContDiffOn ℝ ∞ (coordinate (c j) η) (c j).target) →
      (∀ x ∉ K, η x = 0) → ∀ g : X → ℝ, Measurable g →
      (∀ j i, R.kind j = .boundary i → ∀ y ∈ (c j).target, y i = 0 →
        face (c j) η i y = (v j y).re * g ((c j).symm y)) →
      (R.boundaryIntegral C K η).re = ∫ x, g x ∂σ := by
  obtain ⟨P,hP⟩ := nonnegative_partition C K
  let σ (j : P.Index) := chartMeasure (c (P.chart j)) (P.weight j)
    (v (P.chart j)) (R.kind (P.chart j))
  refine ⟨∑ j, σ j,?_⟩
  intro η hη hs g hg he
  have hj (j : P.Index) : Integrable g (σ j) ∧
      (R.chartBoundary (P.chart j) (weightedSection (P.weight j) η)).re = ∫ x, g x ∂σ j :=
    chart_formula _ _ (P.weight j).property.continuous (hP j) (P.subordinate j)
      (P.compact j) (hv _) (hpos _) η
      (weighted_coordinate_smooth _ (C.smooth _) (P.weight j) η (hη _))
      g hg _ (he _)
  rw [R.boundaryIntegral_eq_partition C K P η hη hs,BoundaryDomainCharts.boundarySum,
    Complex.re_sum,integral_finsetSum_measure (fun j _ => (hj j).1)]
  exact Finset.sum_congr rfl fun j _ => (hj j).2

end DivisorNeighborhoods.Trace.Faces
