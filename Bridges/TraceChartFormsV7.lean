module

public import Bridges.TraceMixedV7
public import Bridges.LectureWedge

/-!
# The chart calculation for the compact tests in (2.8)

Compute the complementary coefficients using the ANNS exterior algebra.
The chart map is only required to respect the two first derivatives.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set MeasureTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source
open Lelong DivisorCurrent Plurisubharmonic.Representation
open scoped Topology Manifold ContDiff NNReal ENNReal Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {P : Patch n X} {U : Opens (H n)}

namespace ChartTest
open Bidegree

/-- Wedge on the left by dzᵢ and dbar zⱼ. The factor 2ⁿ converts the
positive volume of ANNS III.1.5 to real coordinate volume. -/
def complement (i j : Fin n) : Alg n →ₗ[ℂ] ℂ :=
  ((2 : ℂ)^n * (Complex.I / (2 * (Real.pi : ℂ)))) •
    ((Bidegree.density n).comp ((LinearMap.mulLeft ℂ (basisGen .hol i)).comp
      (LinearMap.mulLeft ℂ (basisGen .anti j))))

/-- Equality of scalar fields, before any choice of compact support. -/
theorem coefficient (w : Bidegree.Field (Scalar U) n) :
    component ((2 : ℂ)^n • Bidegree.density n)
      (d (direction U) (dc (direction U) w)) =
    ∑ i : Fin n, ∑ j : Fin n, partialOp (direction U) .hol i
      (partialOp (direction U) .anti j (component (complement i j) w)) := by
  rw [ddc_forms]
  induction w using TensorProduct.inductionOn with
  | tmul f a =>
    simp only [onForms,derivative,derive_simple,map_sum,Finset.smul_sum,
      map_smul,component_pure,complement,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.mulLeft_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [smul_smul]
      congr 1
      ring
  | add v w hv hw => simp only [map_add,smul_add,hv,hw,Finset.sum_add_distrib]

theorem component_value (w : Bidegree.Field (Scalar U) n) (p : Alg n →ₗ[ℂ] ℂ)
    (x : H n) : (component p w).val x = p (evaluate U x w) :=
  sample_component (evalScalar U x) p w

/-- A chart scalar with support in a compact subset of the chart is
already a test function, since ANNS scalars vanish off the open set. -/
def toTest (f : Scalar U) (K : Set (H n)) (hk : IsCompact K) (hu : K ⊆ U)
    (hf : ∀ x ∈ U, x ∉ K → f.val x = 0) : Bidegree.Test U := by
  have ht : tsupport f.val ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    by_contra hn
    exact hx (if h : x ∈ U then hf x h hn else f.property.2 x h)
  refine ⟨f.val,contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hu⟩
  intro x
  by_cases h : x ∈ U
  · exact scalar_smooth f h
  have hx : x ∉ tsupport f.val := fun hx => h (hu (ht hx))
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  exact contDiffAt_const.congr_of_eventuallyEq he

/-- Only the undifferentiated form needs a support condition. -/
theorem tests (w : Bidegree.Field (Scalar U) n) (K : Set (H n))
    (hk : IsCompact K) (hu : K ⊆ U) (hw : ∀ i j : Fin n,
      ∀ x ∈ U, x ∉ K → complement i j (evaluate U x w) = 0) :
    ∃ ψ : Fin n → Fin n → Bidegree.Test U, ∀ x ∈ U,
      ((2 : ℂ)^n * Bidegree.density n (evaluate U x
        (d (direction U) (dc (direction U) w)))).re = mixedSum ψ x := by
  let ψ (i j : Fin n) := toTest (component (complement i j) w) K hk hu (by
    intro x hx hn
    rw [component_value,hw i j x hx hn])
  refine ⟨ψ,fun x hx => ?_⟩
  have h := congrArg (evalScalar U x) (coefficient w)
  rw [sample_component,LinearMap.smul_apply,smul_eq_mul,map_sum] at h
  rw [← show sample (evalScalar U x) = (evaluate U x : Bidegree.Field (Scalar U) n →ₗ[ℂ] Alg n)
    from rfl,h,Complex.re_sum,mixedSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mixedTest_apply]
  exact congrArg Complex.re (hessian_entry (component (complement i j) w) hx i j)

open OneOne Exterior Lecture Positivity
open scoped ComplexOrder

theorem word_degree {p : ℕ} (s : Side) (r : Fin p → H n) :
    ∃ a : Piece (H n) p, realize n (word s r) = put a := by
  induction p with
  | zero =>
    refine ⟨scalar 1,?_⟩
    rw [word_zero,map_one,put_scalar,map_one]
  | succ p ih =>
    obtain ⟨b,hb⟩ := ih (Fin.tail r)
    have h : realize n (gen s (r 0)) = put (letterForm n (letter s (r 0))) := by
      rw [realize,gen,ExteriorAlgebra.lift_ι_apply,LinearMap.comp_apply]
    rw [← Fin.cons_self_tail r,word_succ,map_mul,h,hb,put_mul]
    have aux {j k : ℕ} (a : Piece (H n) j) (e : j = k) :
        ∃ b : Piece (H n) k, put a = put b := by subst k; exact ⟨a,rfl⟩
    exact aux _ (Nat.add_comm 1 p)

/-- Only the full exterior word contributes to the real top form. -/
theorem top_degree (L : Total (H n) →ₗ[ℂ] ℂ)
    (hL : ∀ v, part (2*n) v = 0 → L v = 0) (a : Alg n) :
    L (realize n a) =
      Bidegree.density n a * L (realize n (Bidegree.volume n)) := by
  refine exterior_induction (fun u => L (realize n u) =
    Bidegree.density n u * L (realize n (Bidegree.volume n))) ?_ (by simp) ?_ ?_ a
  · intro p q J K
    by_cases h : (n,n) = (p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [full_monomial,map_smul,map_smul,map_smul,density_volume,smul_eq_mul,
        smul_eq_mul,mul_one]
    have hp := Fintype.card_le_of_injective _ J.injective
    have hq := Fintype.card_le_of_injective _ K.injective
    simp only [Fintype.card_fin] at hp hq
    have hne : p+q ≠ 2*n := by simp only [Prod.mk.injEq] at h; omega
    obtain ⟨u,hu⟩ := word_degree .hol (selector J).row
    obtain ⟨v,hv⟩ := word_degree .anti (selector K).row
    rw [density_zero (basis_type J K) h,zero_mul,monomial,map_mul,hu,hv,put_mul]
    exact hL _ (part_other hne _)
  · intro u v hu hv
    rw [map_add,map_add,map_add,add_mul,hu,hv]
  · intro z u hu
    simp only [map_smul,smul_eq_mul,hu,mul_assoc]

/-- Normalize against ωⁿ/n!, with A the positive Hermitian matrix of
the metric in the chart. -/
theorem top_density (L : Total (H n) →ₗ[ℂ] ℂ)
    (hL : ∀ v, part (2*n) v = 0 → L v = 0) {A : Mat n} (hA : A.PosDef)
    (hn : L (realize n (riemannianVolume A)) = 1) (a : Alg n) :
    A.det * L (realize n a) = Bidegree.density n a := by
  rw [riemannianVolume_eq hA,map_smul,map_smul,smul_eq_mul] at hn
  rw [top_degree L hL,mul_left_comm,hn,mul_one]

end ChartTest

open Exterior Bidegree OneOne
open scoped ComplexOrder

variable {r : ℕ} [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (H n) X]
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    (m : Kahler.Model C (id : X → X) ν k b)

/-- Smooth forms in one ordinary complex chart. T converts covectors
from chart to point coordinates. No second derivative or top coefficient
formula is included in the chart data. -/
structure FormChart (P : Patch n X) (q : P.R.space) where
  form : m.B → Bidegree.Field (Scalar (Lelong.domain P.h P.a q)) n
  exterior : ∀ v, form (m.D.d v) = d (direction _) (form v)
  conjugate : ∀ v, form (m.D.dc v) = dc (direction _) (form v)
  T : Lelong.domain P.h P.a q → H n →L[ℝ] H n
  value : ∀ v z, pull (T z) (Lecture.realize n (evaluate _ z.val (form v))) =
    m.ev (P.chartPoint q z) v
  matrix : Lelong.domain P.h P.a q → Mat n
  positive : ∀ z, (matrix z).PosDef
  metric : ∀ z, evaluate _ z.val (form m.Ω) = ppForm singleRow (matrix z)
  measurable : Measurable (P.chartPoint q)
  volume_eq : ν.restrict (range (P.chartPoint q)) = Measure.map (P.chartPoint q)
    ((P.haar q).withDensity (fun z => ENNReal.ofReal ((2:ℂ)^n * (matrix z).det).re))

namespace FormChart
variable {m} {q : P.R.space} (D : FormChart m P q)

def jac (z : Lelong.domain P.h P.a q) : ℝ≥0 :=
  ⟨((2:ℂ)^n * (D.matrix z).det).re,
    (Complex.pos_iff.mp (mul_pos (pow_pos (by norm_num : (0:ℂ) < 2) n)
      (D.positive z).det_pos)).1.le⟩

theorem jac_complex (z : Lelong.domain P.h P.a q) :
    ((D.jac z : ℝ) : ℂ) = (2:ℂ)^n * (D.matrix z).det := by
  have h := Complex.pos_iff.mp (mul_pos (pow_pos (by norm_num : (0:ℂ) < 2) n)
    (D.positive z).det_pos)
  exact Complex.ext rfl h.2

theorem jac_pos (z : Lelong.domain P.h P.a q) : 0 < D.jac z :=
  (Complex.pos_iff.mp (mul_pos (pow_pos (by norm_num : (0:ℂ) < 2) n)
    (D.positive z).det_pos)).1

variable (ht : ∀ x v, part (2*n) v = 0 → m.top x v = 0)
include ht

theorem read_density (z : Lelong.domain P.h P.a q) (a : Alg n) :
    (D.matrix z).det *
      m.top (P.chartPoint q z) (pull (D.T z) (Lecture.realize n a)) = Bidegree.density n a := by
  let x := P.chartPoint q z
  let L := (m.top x).comp (pull (D.T z)).toLinearMap
  have hl : ∀ v, part (2*n) v = 0 → L v = 0 := by
    intro v hv
    apply ht
    rw [AlgHom.toLinearMap_apply,part_pull,hv]
    rfl
  apply ChartTest.top_density L hl (D.positive z) _ a
  have h := D.value m.Ω z
  rw [D.metric] at h
  have hn := m.normal (P.chartPoint q z)
  rw [Fintype.card_fin,divided] at hn
  rw [remark_1_25_volume (D.positive z),LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_smul,map_pow,map_smul,map_pow,h]
  exact hn

theorem scaled_top (v : m.B) (z : Lelong.domain P.h P.a q) :
    ((D.jac z : ℝ) : ℂ) * m.top (P.chartPoint q z) (m.ev (P.chartPoint q z) v) =
      (2 : ℂ)^n * Bidegree.density n (evaluate _ z.val (D.form v)) := by
  rw [D.jac_complex,mul_assoc,← D.read_density ht,D.value]

theorem jac_continuous : Continuous D.jac := by
  let U := Lelong.domain P.h P.a q
  let w := D.form (m.Ω ^ n)
  let f (z : U) := ((n.factorial : ℂ)⁻¹) *
    ((2 : ℂ)^n * Bidegree.density n (evaluate U z.val w))
  have hf : Continuous f :=
    continuous_const.mul (continuous_const.mul
      ((WithFrame.smooth_coordinate w (Bidegree.density n)).continuousOn.domRestrict))
  have he (z : U) : f z = ((D.jac z : ℝ) : ℂ) := by
    have hn := m.normal (P.chartPoint q z)
    rw [Fintype.card_fin,divided,map_smul,smul_eq_mul] at hn
    unfold f w
    rw [← D.scaled_top ht,map_pow,mul_left_comm,hn,mul_one]
  have h : Continuous (fun z => (D.jac z : ℝ)) :=
    (Complex.continuous_re.comp hf).congr fun z => by rw [Function.comp_apply,he]; rfl
  exact h.subtype_mk (fun z => (D.jac z).property)

def volume : P.Volume q ν where
  measurable := D.measurable
  jac := D.jac
  meas := (D.jac_continuous ht).measurable
  pos := Eventually.of_forall D.jac_pos
  volume_eq := by
    rw [D.volume_eq]
    congr 2
    funext z
    change ENNReal.ofReal (D.jac z : ℝ) = (D.jac z : ℝ≥0∞)
    rw [ENNReal.ofReal_coe_nnreal]

theorem complement_zero (v : m.B) (z : Lelong.domain P.h P.a q)
    (hz : P.chartPoint q z ∉ m.rep.support v) (i j : Fin n) :
    ChartTest.complement i j (evaluate _ z.val (D.form v)) = 0 := by
  have hv : m.ev (P.chartPoint q z) v = 0 := by
    rw [m.supp] at hz
    exact not_not.mp fun h => hz (subset_closure h)
  rw [ChartTest.complement,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,LinearMap.mulLeft_apply,← D.read_density ht z,
    map_mul (Lecture.realize n),map_mul (Lecture.realize n),map_mul (pull (D.T z)),
    map_mul (pull (D.T z)),D.value,hv,mul_zero,mul_zero,map_zero,mul_zero,smul_zero]

theorem mixed (v : m.B) (hk : IsCompact (m.rep.support v))
    (hs : m.rep.support v ⊆ range (P.chartPoint q)) :
    ∃ ψ : Fin n → Fin n → Bidegree.Test (Lelong.domain P.h P.a q),
      ∀ z : Lelong.domain P.h P.a q, (D.jac z : ℝ) *
        m.coeff (m.D.ddc v) (P.chartPoint q z) = mixedSum ψ z := by
  let U := Lelong.domain P.h P.a q
  let K := P.chartPoint q ⁻¹' m.rep.support v
  have hc : IsCompact K := (P.chartEmbedding q).isInducing.isCompact_preimage' hk hs
  have hu : (Subtype.val : U → H n) '' K ⊆ (U : Set (H n)) :=
    fun _ h => by obtain ⟨z,_,rfl⟩ := h; exact z.property
  obtain ⟨ψ,hψ⟩ := ChartTest.tests (D.form v) _ (hc.image continuous_subtypeVal) hu
    (fun i j x hx hn => D.complement_zero ht v ⟨x,hx⟩
      (fun h => hn ⟨⟨x,hx⟩,h,rfl⟩) i j)
  refine ⟨ψ,fun z => ?_⟩
  have h := congrArg Complex.re (D.scaled_top ht (m.D.ddc v) z)
  rw [Complex.re_ofReal_mul,Forms.Calculus.ddc,D.exterior,D.conjugate] at h
  exact h.trans (hψ z.val z.property)

end FormChart

variable {m}

/-- Compact scalar tests and the single-chart identity are consequences
of the first-order form coordinates and the Kähler volume convention. -/
def chartCoordinates (ht : ∀ x v, part (2*n) v = 0 → m.top x v = 0)
    (D : ∀ q, FormChart m P q) : MixedCoordinates m P where
  volume q := (D q).volume ht
  mixed q v hk hs := by
    obtain ⟨ψ,hψ⟩ := (D q).mixed ht v hk hs
    exact ⟨ψ,Eventually.of_forall hψ⟩

variable {I : Type} {W : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    {e : Equations Y L} {i : I} (m) (F : Frame e i)

structure FormData where
  chart : ∀ q, FormChart m F.patch q
  sources : ∀ P : Weil.Component F.patch.R,
    (Lelong.div F.patch.h F.f F.regular).val P ≠ 0 → Nonempty (Source F.patch.R P.val)

variable {m F}

def FormData.testData (D : FormData m F)
    (ht : ∀ x v, part (2*n) v = 0 → m.top x v = 0) : TestData m F :=
  ⟨chartCoordinates ht D.chart,D.sources⟩

end DivisorNeighborhoods.Trace.PL
