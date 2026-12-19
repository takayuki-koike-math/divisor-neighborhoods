module

public import Bridges.TraceSmoothV7
public import Bridges.Gluing

/-!
# The partition used to sum the local inequalities of Lemma 2.2
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler Exterior Coefficients Filter Set MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {ι : Type*} [Fintype ι] {Ω : TopologicalSpace.Opens X} {V : ι → Set X}

/-- The weights are defined on the ambient manifold, with compact
support in their respective coordinate neighborhoods. -/
structure LocalWeights (n : ℕ) [ChartedSpace (H n) X] (Ω : TopologicalSpace.Opens X)
    (V : ι → Set X) where
  φ : ι → X → ℝ
  smooth : ∀ j, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (φ j)
  compact : ∀ j, HasCompactSupport (φ j)
  supported : ∀ j, tsupport (φ j) ⊆ V j
  nonneg : ∀ j x, 0 ≤ φ j x
  le_one : ∀ j x, φ j x ≤ 1
  one : ∀ x ∈ closure (Ω : Set X), ∀ᶠ y in 𝓝 x, ∑ j, φ j y = 1

theorem local_weights [T2Space X] [SigmaCompactSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    (ho : ∀ j, IsOpen (V j)) (hc : ∀ j, IsCompact (closure (V j)))
    (hcov : closure (Ω : Set X) ⊆ ⋃ j, V j) :
    Nonempty (LocalWeights n Ω V) := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨W,hW,hsub,hi⟩ := normal_exists_closure_subset isClosed_closure (isOpen_iUnion ho) hcov
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,H n) isClosed_closure V ho hi
  refine ⟨⟨fun j => ρ j,fun j => (ρ j).contMDiff,?_,hρ,ρ.nonneg,ρ.le_one,?_⟩⟩
  · exact fun j => (hc j).of_isClosed_subset (isClosed_tsupport _) ((hρ j).trans subset_closure)
  · intro x hx
    filter_upwards [hW.mem_nhds (hsub hx)] with y hy
    exact ρ.sum_finsupport' y (subset_closure hy) (Finset.subset_univ _)

private theorem ddc_add {u v : H n → ℝ} {z : H n}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    Connection.ddc (u + v) z = Connection.ddc u z + Connection.ddc v z := by
  have hd : fderiv ℝ (u + v) =ᶠ[𝓝 z] (fderiv ℝ u + fderiv ℝ v) := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with p hp hq
    exact fderiv_add (hp.differentiableAt (by simp)) (hq.differentiableAt (by simp))
  apply ext₂
  intro a b
  rw [ContinuousAlternatingMap.add_apply,ddc_eval (f := u + v) (hu.add hv),ddc_eval hu,ddc_eval hv,
    hd.fderiv_eq, fderiv_add ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      ((hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
  simp only [add_apply]
  push_cast
  ring

private theorem ddc_constant (c : ℝ) (z : H n) : Connection.ddc (fun _ => c) z = 0 := by
  apply ext₂
  intro v w
  rw [ddc_eval contDiffAt_const]
  simp

namespace LocalWeights
variable (w : LocalWeights n Ω V)

def errorForm (j : ι) (x : Ω) : Piece (H n) 2 := levi (H n) (w.φ j) x.val

/-- The vanishing sum in the last display of Lemma 2.2. -/
theorem cancellation : ∑ j, w.errorForm j = 0 := by
  classical
  funext x
  let c := chartAt (H n) x.val
  let z := c x.val
  let f := fun j => localFn (H n) (w.φ j) x.val
  have hf (j) : ContDiffAt ℝ 2 (f j) z :=
    (Coordinates.smooth_pull (w.smooth j x.val)).of_le (by simp)
  have he (s : Finset ι) : ContDiffAt ℝ 2 (∑ j ∈ s, f j) z ∧
      Connection.ddc (∑ j ∈ s, f j) z = ∑ j ∈ s, w.errorForm j x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      exact ⟨contDiffAt_const,ddc_constant _ _⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,ddc_add (hf j) ih.1,ih.2]
      exact ⟨(hf j).add ih.1,rfl⟩
  have h : (∑ j, f j) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [Coordinates.pull_eventually (H n) x.val
      (w.one x.val (subset_closure x.property))] with u hu
    rw [Finset.sum_apply]
    exact hu
  rw [Finset.sum_apply,← (he Finset.univ).2,Connection.ddc_congr h]
  exact ddc_constant _ _

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (j₀ : ι)

open Classical in
/-- The ambient L² space also contains functions supported outside Ω.
Assign that complement to one index. This has no effect on zero extensions. -/
def root (j : ι) (x : X) : ℝ :=
  if x ∈ Ω then Real.sqrt (w.φ j x) else if j = j₀ then 1 else 0

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem root_on (j : ι) {x : X} (hx : x ∈ Ω) :
    w.root j₀ j x = Real.sqrt (w.φ j x) := by simp [root,hx]

theorem product_mem (j : ι) (u : Lp ℝ 2 μ) :
    MemLp (fun x => w.root j₀ j x * u x) 2 μ := by
  classical
  have hm : Measurable (w.root j₀ j) :=
    Measurable.ite Ω.isOpen.measurableSet ((w.smooth j).continuous.sqrt.measurable)
      measurable_const
  apply (Lp.memLp u).mono (hm.aestronglyMeasurable.mul (Lp.stronglyMeasurable u).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases hx : x ∈ Ω
  · rw [w.root_on j₀ j hx,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (w.le_one j x)
  · by_cases h : j = j₀ <;> simp [root,hx,h]

def weight (j : ι) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun u := (product_mem w μ j₀ j u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(product_mem w μ j₀ j (u+v)).coeFn_toLp,
      Lp.coeFn_add ((product_mem w μ j₀ j u).toLp _) ((product_mem w μ j₀ j v).toLp _),
      (product_mem w μ j₀ j u).coeFn_toLp,(product_mem w μ j₀ j v).coeFn_toLp,
      Lp.coeFn_add u v] with x hx hy hu hv he
    rw [hx,hy,Pi.add_apply,hu,hv,he,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(product_mem w μ j₀ j (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((product_mem w μ j₀ j u).toLp _),
      (product_mem w μ j₀ j u).coeFn_toLp,Lp.coeFn_smul c u] with x hx hy hu he
    simp only [RingHom.id_apply,hx,hy,Pi.smul_apply,hu,he,smul_eq_mul]
    ring

theorem weight_ae (j : ι) (u : Lp ℝ 2 μ) :
    ⇑(w.weight μ j₀ j u) =ᵐ[μ] fun x => w.root j₀ j x * u x :=
  (product_mem w μ j₀ j u).coeFn_toLp

theorem weight_symmetric (j : ι) (u v : Lp ℝ 2 μ) :
    ⟪w.weight μ j₀ j u,v⟫_ℝ = ⟪u,w.weight μ j₀ j v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.weight_ae μ j₀ j u,w.weight_ae μ j₀ j v] with x hu hv
  rw [hu,hv,Real.inner_apply,Real.inner_apply]
  ring

theorem weight_squares (u : Lp ℝ 2 μ) : ∑ j, w.weight μ j₀ j (w.weight μ j₀ j u) = u := by
  classical
  have e (x : X) : ∑ j, w.root j₀ j x ^ 2 = 1 := by
    by_cases hx : x ∈ Ω
    · simp_rw [fun j => w.root_on j₀ j hx,fun j => Real.sq_sqrt (w.nonneg j x)]
      exact (w.one x (subset_closure hx)).self_of_nhds
    · simp [root,hx,ite_pow]
  apply Lp.ext
  have h (j : ι) : ∀ᵐ x ∂μ, w.weight μ j₀ j (w.weight μ j₀ j u) x =
      w.root j₀ j x ^ 2 * u x := by
    filter_upwards [w.weight_ae μ j₀ j u,w.weight_ae μ j₀ j (w.weight μ j₀ j u)] with x hu hv
    rw [hv,hu,sq,mul_assoc]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => w.weight μ j₀ j (w.weight μ j₀ j u)),
    ae_all_iff.mpr h] with x hsum hx
  rw [hsum,Finset.sum_apply]
  simp_rw [hx]
  rw [← Finset.sum_mul,e,one_mul]

end LocalWeights
end DivisorNeighborhoods.Trace
