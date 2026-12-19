module

public import Bridges.TraceDivisorV7

/-!
# Smooth test forms for the local formula in (2.8)

Polarize each mixed derivative into directional contractions of ANNS
tests. After accounting for the Haar factor of each projection, the
horizontal tests can be assembled with a finite partition of unity.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set MeasureTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Lelong DivisorCurrent Plurisubharmonic.Representation Bidegree.MeasureCoefficients
open scoped Topology Manifold ContDiff NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {P : Patch n X} {U : Opens (H n)}

private theorem contract_smul (a : ℂ) (φ : Bidegree.Test U) (v z : H n) :
    contractTest v (a • φ) z = a * contractTest v φ z := by
  have he : contractTest v (a • φ) = a • contractTest v φ := by
    simp only [contractTest,mixedTest,map_smul,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he]
  rfl

/-- The four directional tests in the ANNS polarization identity. -/
theorem polarized_mixed (φ : Bidegree.Test U) (i j : Fin n) (z : H n) :
    mixedTest i j φ z =
      polar (fun t => contractTest (polarVec i j t) φ z) := by
  rw [mixedTest_apply,← polar_value (Levi.hessian φ z) i j]
  simp only [OneOne.value_eq_h,contractTest_apply]

/-- A finite sum of the horizontal tests appearing in III.2.99.
Empty sums are allowed, for instance for a zero direction. -/
def Rows (P : Patch n X) (ν : Measure X) (g : X → ℝ) :=
  ∃ (k : ℕ) (r : Fin k → Row P ν), ∀ᵐ x ∂ν, g x = ∑ a, (r a).density x

namespace Rows

theorem zero : Rows P ν (fun _ => 0) :=
  ⟨0,Fin.elim0,Eventually.of_forall fun _ => by simp⟩

theorem congr {f g : X → ℝ} (h : Rows P ν f) (he : f =ᵐ[ν] g) : Rows P ν g := by
  obtain ⟨k,r,hr⟩ := h
  exact ⟨k,r,he.symm.trans hr⟩

theorem sum {S : Type} [Fintype S] (f : S → X → ℝ) (h : ∀ i, Rows P ν (f i)) :
    Rows P ν (fun x => ∑ i, f i x) := by
  choose k r hr using h
  let A := Σ i, Fin (k i)
  let e := Fintype.equivFin A
  refine ⟨_,fun a => r (e.symm a).1 (e.symm a).2,?_⟩
  filter_upwards [ae_all_iff.mpr hr] with x hx
  simp_rw [hx]
  rw [← Fintype.sum_sigma (fun a : A => (r a.1 a.2).density x)]
  exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm

theorem directional (c : Chart P ν) (a : ℂ) (v : H n)
    (φ : Bidegree.Test (Lelong.domain P.h P.a c.q)) :
    Rows P ν (fun x => (c.jac x : ℝ) * (a * contractTest v φ (c.coord x)).re) := by
  by_cases hv : v = 0
  · simpa [hv,contractTest] using (zero (P := P) (ν := ν))
  obtain ⟨β,rfl⟩ := exists_split_dir v hv
  let b : ℝ := (factor β : ℝ) / Real.pi
  let r : Row P ν := ⟨c,β,((b : ℂ)⁻¹ * a) • φ⟩
  have hb : b ≠ 0 := (div_pos (NNReal.coe_pos.mpr (factor_pos β)) Real.pi_pos).ne'
  refine ⟨1,fun _ => r,Eventually.of_forall fun x => ?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
  change _ = (c.jac x : ℝ) * (b * (contractTest (dir β) (((b : ℂ)⁻¹ * a) • φ) (c.coord x)).re)
  rw [contract_smul,← Complex.re_ofReal_mul,← mul_assoc,mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.mpr hb)]

theorem mixed (c : Chart P ν) (i j : Fin n)
    (φ : Bidegree.Test (Lelong.domain P.h P.a c.q)) :
    Rows P ν (fun x => (c.jac x : ℝ) * (mixedTest i j φ (c.coord x)).re) := by
  let a : Fin 4 → ℂ := ![(4:ℂ)⁻¹,-(4:ℂ)⁻¹,(4:ℂ)⁻¹ * Complex.I,-((4:ℂ)⁻¹ * Complex.I)]
  refine (sum _ (fun t : Fin 4 => directional c (a t) (polarVec i j t) φ)).congr ?_
  filter_upwards with x
  rw [polarized_mixed,← Finset.mul_sum,← Complex.re_sum,Fin.sum_univ_four,polar]
  rw [show a 0 = (4 : ℂ)⁻¹ from rfl,show a 1 = -(4 : ℂ)⁻¹ from rfl,
    show a 2 = (4 : ℂ)⁻¹ * Complex.I from rfl,show a 3 = -((4 : ℂ)⁻¹ * Complex.I) from rfl]
  congr 2
  ring

end Rows

namespace Patch

variable (P) (q : P.R.space)

abbrev chartPoint (z : Lelong.domain P.h P.a q) : X := P.j ((P.a.coord q).symm z)

omit [MeasurableSpace X] in
theorem chartEmbedding : Topology.IsOpenEmbedding (P.chartPoint q) :=
  P.emb.comp (P.a.coord q).symm.isOpenEmbedding_restrict

abbrev haar : Measure (Lelong.domain P.h P.a q) := Measure.comap Subtype.val volume

abbrev chartVolume : Measure X := Measure.map (P.chartPoint q) (P.haar q)

theorem chartSigmaFinite (hm : MeasurableEmbedding (P.chartPoint q)) :
    SigmaFinite (P.chartVolume q) := by
  let : SigmaFinite (P.haar q) := by
    apply SigmaFinite.of_map _ (measurable_subtypeVal.aemeasurable)
    let W := Lelong.domain P.h P.a q
    have h : SigmaFinite ((volume : Measure (H n)).restrict W) := inferInstance
    rw [← map_comap_subtypeVal W.isOpen.measurableSet] at h
    exact h
  exact hm.sigmaFinite_map

variable [IsFiniteMeasure ν]

def chart (hm : MeasurableEmbedding (P.chartPoint q)) (ha : P.chartVolume q ≪ ν) :
    Chart P ν where
  q := q
  coord := Function.extend (P.chartPoint q) Subtype.val (fun _ => 0)
  left z hz := hm.injective.extend_apply _ _ (⟨z,hz⟩ : Lelong.domain P.h P.a q)
  measurable := hm
  jac x := ((P.chartVolume q).rnDeriv ν x).toNNReal
  meas := ENNReal.measurable_toNNReal.comp (Measure.measurable_rnDeriv _ _)
  volume_eq := by
    let := P.chartSigmaFinite q hm
    refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq _ _ ha)
    filter_upwards [Measure.rnDeriv_lt_top (P.chartVolume q) ν] with x hx
    exact ENNReal.coe_toNNReal hx.ne

end Patch

/-- Scalar local expression of the top coefficient of ddᶜv. The
matrix entries include the constants of the volume convention. -/
def mixedSum (ψ : Fin n → Fin n → Bidegree.Test U) (z : H n) : ℝ :=
  ∑ i, ∑ j, (mixedTest i j (ψ i j) z).re

theorem mixed_rows (c : Chart P ν)
    (ψ : Fin n → Fin n → Bidegree.Test (Lelong.domain P.h P.a c.q)) :
    Rows P ν (fun x => (c.jac x : ℝ) * mixedSum ψ (c.coord x)) := by
  simp only [mixedSum,Finset.mul_sum]
  exact Rows.sum _ (fun i => Rows.sum _ (fun j => Rows.mixed c i j (ψ i j)))

theorem mixed_integrable (ψ : Fin n → Fin n → Bidegree.Test U) :
    Integrable (mixedSum ψ) volume := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  let f := mixedTest i j (ψ i j)
  exact (f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).re

/-- The coefficient identity only has to be checked in a single
chart, as an ordinary integral identity on its measurable subsets.
The local volume conversion and the horizontal test rows are then
constructed in Lean. -/
theorem rows_of_chart [IsFiniteMeasure ν] (q : P.R.space)
    (hm : MeasurableEmbedding (P.chartPoint q)) (ha : P.chartVolume q ≪ ν)
    {g : X → ℝ} (hg : Integrable g ν)
    (ψ : Fin n → Fin n → Bidegree.Test (Lelong.domain P.h P.a q))
    (he : ∀ S : Set X, MeasurableSet S → (∫ x in S, g x ∂ν) =
      ∫ z in P.chartPoint q ⁻¹' S, mixedSum ψ z ∂P.haar q) :
    Rows P ν g := by
  let c := P.chart q hm ha
  let F := mixedSum ψ ∘ c.coord
  have hv : ν.withDensity (fun x => (c.jac x : ℝ≥0∞)) = P.chartVolume q := c.volume_eq
  have hF : F ∘ P.chartPoint q = mixedSum ψ ∘ Subtype.val := by
    funext z
    exact congrArg (mixedSum ψ) (c.left z z.property)
  have hf : Integrable (fun x => c.jac x • F x) ν := by
    rw [← integrable_withDensity_iff_integrable_smul c.meas,hv,
      Patch.chartVolume,hm.integrable_map_iff,hF]
    exact (integrableOn_iff_comap_subtypeVal (Lelong.domain P.h P.a q).isOpen.measurableSet).mp
      (mixed_integrable ψ).integrableOn
  refine (mixed_rows c ψ).congr ?_
  change (fun x => c.jac x • F x) =ᵐ[ν] g
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hf.integrableOn)
    (fun _ _ _ => hg.integrableOn)
  intro S hS _
  rw [← setIntegral_withDensity_eq_setIntegral_smul c.meas F hS,hv,Patch.chartVolume,
    hm.setIntegral_map,he S hS]
  exact setIntegral_congr_fun (hm.measurable hS) (fun z _ => congrFun hF z)

namespace Patch

variable (P) (q : P.R.space)

/-- Ordinary positive volume density in a complex coordinate chart,
relative to Lebesgue measure on the chart target. -/
structure Volume (ν : Measure X) where
  measurable : Measurable (P.chartPoint q)
  jac : Lelong.domain P.h P.a q → ℝ≥0
  meas : Measurable jac
  pos : ∀ᵐ z ∂P.haar q, 0 < jac z
  volume_eq : ν.restrict (range (P.chartPoint q)) =
    Measure.map (P.chartPoint q) ((P.haar q).withDensity (fun z => (jac z : ℝ≥0∞)))

namespace Volume

variable {P q} (d : P.Volume q ν)

include d in
theorem embedding [OpensMeasurableSpace X] : MeasurableEmbedding (P.chartPoint q) := by
  let e := (P.chartEmbedding q).isEmbedding.toHomeomorph
  apply MeasurableEmbedding.of_measurable_inverse_on_range d.measurable
    (P.chartEmbedding q).isOpen_range.measurableSet e.symm.continuous.measurable
  exact fun z => e.left_inv z

include d in
theorem absolute [OpensMeasurableSpace X] : P.chartVolume q ≪ ν := by
  have h : P.haar q ≪ (P.haar q).withDensity (fun z => (d.jac z : ℝ≥0∞)) := by
    apply withDensity_absolutelyContinuous' (d.meas.coe_nnreal_ennreal.aemeasurable)
    filter_upwards [d.pos] with z hz
    exact ENNReal.coe_ne_zero.mpr hz.ne'
  have h' := h.map d.measurable
  rw [← d.volume_eq] at h'
  exact h'.trans Measure.absolutelyContinuous_restrict

/-- Changing variables in the chart equation requires no derivatives
of the volume density. -/
theorem rows [OpensMeasurableSpace X] [IsFiniteMeasure ν]
    {g : X → ℝ} (hg : Integrable g ν) (hs : Function.support g ⊆ range (P.chartPoint q))
    (ψ : Fin n → Fin n → Bidegree.Test (Lelong.domain P.h P.a q))
    (he : ∀ᵐ z ∂P.haar q, (d.jac z : ℝ) * g (P.chartPoint q z) = mixedSum ψ z) :
    Rows P ν g := by
  apply rows_of_chart q d.embedding d.absolute hg ψ
  intro S hS
  have hm := (P.chartEmbedding q).isOpen_range.measurableSet
  have h : ∫ x in S, g x ∂ν = ∫ x in S, g x ∂ν.restrict (range (P.chartPoint q)) := by
    rw [Measure.restrict_comm hS]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => not_not.mp fun h => hx (hs h))).symm
  rw [h,d.volume_eq,d.embedding.setIntegral_map,setIntegral_withDensity_eq_setIntegral_smul
    d.meas _ (d.measurable hS)]
  exact integral_congr_ae (ae_restrict_of_ae he)

end Volume
end Patch

variable {r : ℕ} [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    [IsFiniteMeasure ν]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)

open Exterior

/-- Only the smooth scalar identity for one coordinate chart is used.
The auxiliary matrix contains the complementary coefficients of a test
form in that chart, with the constants of the chosen normalization. -/
structure MixedCoordinates (P : Patch n X) where
  volume : ∀ q, P.Volume q ν
  mixed : ∀ (q : P.R.space) (v : m.B), IsCompact (m.rep.support v) →
    m.rep.support v ⊆ range (P.chartPoint q) →
    ∃ ψ : Fin n → Fin n → Bidegree.Test (Lelong.domain P.h P.a q),
      ∀ᵐ z ∂P.haar q, ((volume q).jac z : ℝ) *
        m.coeff (m.D.ddc v) (P.chartPoint q z) = mixedSum ψ z

variable {m}

namespace MixedCoordinates

variable (D : MixedCoordinates m P)

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
include D in
theorem chart_rows (q : P.R.space) (v : m.B) (hk : IsCompact (m.rep.support v))
    (hs : m.rep.support v ⊆ range (P.chartPoint q)) :
    Rows P ν (m.coeff (m.D.ddc v)) := by
  obtain ⟨ψ,hψ⟩ := D.mixed q v hk hs
  have hu := (m.support_coeff (m.D.ddc v)).trans ((m.rep.dsupp _).trans (m.rep.dcsupp _))
  exact (D.volume q).rows ((m.continuous _).integrable_of_hasCompactSupport
    (hk.of_isClosed_subset (isClosed_tsupport _) hu))
    ((subset_tsupport _).trans (hu.trans hs)) ψ hψ

private theorem weight_sum {R : Type} [Ring R] [Algebra ℂ R] {S : Type} [Fintype S]
    (v : R) (f : S → ℝ) (h : ∑ i, f i = 1) :
    ∑ i, algebraMap ℂ R (f i) * v = v := by
  rw [← Finset.sum_mul,← map_sum,← Complex.ofReal_sum,h,Complex.ofReal_one,map_one,one_mul]

include D in
theorem rows (v : m.B) (hk : IsCompact (m.rep.support v))
    (hs : m.rep.support v ⊆ range P.j) :
    Rows P ν (m.coeff (m.D.ddc v)) := by
  let V := fun q : P.R.space => range (P.chartPoint q)
  have ho (q) : IsOpen (V q) := (P.chartEmbedding q).isOpen_range
  have cover : m.rep.support v ⊆ ⋃ q, V q := by
    intro x hx
    obtain ⟨q,rfl⟩ := hs hx
    let a := P.a.coord q
    have hq : q ∈ a.source := P.a.mem q
    exact mem_iUnion.mpr ⟨q,⟨a q,a.map_source hq⟩,congrArg P.j (a.left_inv hq)⟩
  let := Gluing.real_manifold (H n) X
  obtain ⟨s,hs'⟩ := hk.elim_finite_subcover V ho cover
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H n) hk.isClosed
    (fun i : ↥s => V i.val) (fun i => ho i.val) (by
      intro x hx
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs' hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hi'⟩)
  have hr (i : ↥s) : Kahler.Regular (H n) (id : X → X) (φ i) :=
    fun x => DivisorNeighborhoods.Coordinates.smooth_pull ((φ i).contMDiff x)
  let a := fun i : ↥s => m.lift (φ i) * v
  have he : ∑ i, a i = v := by
    apply m.faithful
    intro x
    rw [map_sum]
    simp_rw [a,map_mul,m.value (hr _),put_scalar,id_eq]
    by_cases hx : x ∈ m.rep.support v
    · exact weight_sum (m.ev x v) (fun i => φ i x)
        (φ.sum_finsupport' x hx (Finset.subset_univ _))
    · have hz : m.ev x v = 0 := by
        rw [m.supp] at hx
        exact not_not.mp fun h => hx (subset_closure h)
      simp [hz]
  have h (i : ↥s) : Rows P ν (m.coeff (m.D.ddc (a i))) := by
    refine D.chart_rows i.val (a i)
      (hk.of_isClosed_subset (m.rep.closed _) (m.rep.product _ _)) ?_
    rw [m.supp]
    apply Set.Subset.trans _ (hφ i)
    apply closure_mono
    intro x hx
    change φ i x ≠ 0
    intro hz
    apply hx
    rw [show a i = m.lift (φ i) * v from rfl,map_mul,m.value (hr i),id_eq,hz,
      put_scalar,Complex.ofReal_zero,map_zero,zero_mul]
  refine (Rows.sum _ h).congr ?_
  filter_upwards with x
  rw [← he]
  simp only [Forms.Calculus.ddc,Kahler.Model.coeff,map_sum,Complex.re_sum]

include D in
theorem display : Nonempty (Display m P) := by
  have h (v : m.B) : ∃ (k : ℕ) (a : Fin k → Row P ν), IsCompact (m.rep.support v) →
      m.rep.support v ⊆ range P.j →
      ∀ᵐ x ∂ν, m.coeff (m.D.ddc v) x = ∑ i, (a i).density x := by
    by_cases hv : IsCompact (m.rep.support v) ∧ m.rep.support v ⊆ range P.j
    · obtain ⟨k,a,ha⟩ := D.rows v hv.1 hv.2
      exact ⟨k,a,fun _ _ => ha⟩
    exact ⟨0,Fin.elim0,fun hk hs => (hv ⟨hk,hs⟩).elim⟩
  choose k a ha using h
  exact ⟨k,a,ha⟩

end MixedCoordinates

section Frame

variable {I : Type} {W : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    {e : Equations Y L} {i : I} (m) (F : Frame e i)

/-- Chart coefficients and the geometric input of ANNS III.2.99. -/
structure TestData where
  coordinates : MixedCoordinates m F.patch
  sources : ∀ P : Weil.Component F.patch.R,
    (Lelong.div F.patch.h F.f F.regular).val P ≠ 0 → Nonempty (Source F.patch.R P.val)

variable {m F}

def TestData.localData (d : TestData m F) : LocalData m F :=
  ⟨d.coordinates.display.some,d.sources⟩

/-- As in ANNS III.2.96–99, resolution supplies all the needed sources
if it is available. The general desingularization theorem remains an
external input. -/
def TestData.of_resolution (d : MixedCoordinates m F.patch)
    (resolution : Resolution.DesingularizationInput) : TestData m F :=
  ⟨d,fun P _ => source_of_resolution resolution (example_2_31_i F.patch.h) P.property.1⟩

end Frame
end DivisorNeighborhoods.Trace.PL
