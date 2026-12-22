module

public import Bridges.TraceTensorSpaceV7
public import Bridges.TraceLocalV7

/-! # Passage to the limit on a single patch of Lemma 2.3 -/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

private theorem patch_limit {E F V D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup D] [Module ℝ D] [TopologicalSpace.SeparableSpace E] [CompleteSpace E]
    {T : E →ₗ[ℝ] F} {W : E →ₗ[ℝ] E} {P : F →ₗ[ℝ] F} {L : E →ₗ[ℝ] D} {H : D} {b : ℝ}
    (d : LocalDirichlet V T W P L H b) (hT : Continuous T)
    (hw : ∀ x y, ⟪W x,y⟫_ℝ = ⟪x,W y⟫_ℝ) (hp : Continuous P)
    (ht : ∀ x, T (W x) = P (T x)) (hl : ∀ x y, L x = L y → W (W x) = W (W y)) :
    ∃ Z, L Z = H ∧ -b ≤ square T (W Z) := by
  obtain ⟨Z,hZ,htr⟩ := d.representative hT
  have hi (x : E) (hx : L x = H) : W x = W Z := by
    have hh : W (W (x - Z)) = 0 := by rw [map_sub,map_sub,hl x Z (hx.trans hZ.symm),sub_self]
    have hn : ⟪W (x-Z), W (x-Z)⟫_ℝ = 0 := by rw [hw,hh,inner_zero_right]
    exact sub_eq_zero.mp ((map_sub W x Z).symm.trans (inner_self_eq_zero.mp hn))
  let q : DirichletExhaustion V T W P Z b := {
    S := d.S, nested := d.nested, dense := d.dense, complete := d.complete
    u := d.u, load := d.load, equation := d.equation
    rhs := d.rhs, Q := d.Q, nestedQ := d.nestedQ, approx_rhs := d.approx_rhs
    local_trace := congrArg P htr.symm, test := d.test, pairing := d.pairing
    testsAt := d.testsAt, exhaust := d.exhaust
    identify := fun x hx => hi x (d.identify x hx)
    error := d.error, error_at_u := d.error_at_u, smooth := d.smooth }
  obtain ⟨e⟩ := q.toSmooth hw hp
  refine ⟨Z,hZ,?_⟩
  rw [square,ht]
  refine local_hessian_limit e.A e.t (fun k => -(e.error (e.v k))) _ _ _
    e.weak_hessian e.strong_trace ?_ ?_
  · have hv := dirichlet_convergence e.S e.nested e.dense e.u e.v e.mem e.weak
    have hb := ((e.continuous_error.tendsto e.u).comp hv).neg
    rw [e.error_at_u] at hb
    exact hb
  · intro k
    rw [e.stokes]
    linarith [e.levi k]

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}
    (R : Reader κ) (a : forms n Ω)
    [ChartedSpace (H n) X] {ι : Type*} [Fintype ι] {V : ι → Set X}
    (w : LocalWeights n Ω V) (j₀ j : ι)

/-- The square root multiplies the L² representative, never a distribution. -/
theorem weighted_limit [TopologicalSpace.SeparableSpace (Space μ n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℝ}
    (d : LocalDirichlet E (trace μ n) (weight μ w j₀ j) (w.weight μ j₀ j)
      (((partition μ w j₀).weight j).comp (partition μ w j₀).into)
      ((partition μ w j₀).weight j (R.field μ a)) b) :
    ∃ A : Space μ n, (⇑A =ᵐ[μ] fun x => Real.sqrt (w.φ j x) • R.extend a x) ∧
      -b ≤ square (trace μ n) A := by
  have hp : Continuous (w.weight μ j₀ j) := by
    refine ((w.weight μ j₀ j).mkContinuous 1 ?_).continuous
    intro z
    have he := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ‖w.weight μ j₀ i z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [partition_norm_sq _ (w.weight_symmetric μ j₀) (w.weight_squares μ j₀) z] at he
    rw [one_mul]
    nlinarith [norm_nonneg z,norm_nonneg (w.weight μ j₀ j z)]
  let M := partition μ w j₀
  obtain ⟨Z,hZ,hb⟩ := patch_limit d (trace_cont μ) (weight_symm μ w j₀ j) hp
    (trace_weight μ w j₀ j) (fun x y e =>
      M.injective ((M.compatible j x).trans (e.trans (M.compatible j y).symm)))
  refine ⟨weight μ w j₀ j Z,?_,hb⟩
  change localWeight μ w j₀ j Z.val = localWeight μ w j₀ j (R.field μ a) at hZ
  filter_upwards [localWeight_ae μ w j₀ j Z.val, localWeight_ae μ w j₀ j (R.field μ a),
    R.field_ae μ a, weight_ae μ w j₀ j Z] with x hz hf ha hw
  rw [hZ,hf,ha] at hz
  rw [hw]
  have he : w.root j₀ j x • Z x = w.root j₀ j x • R.extend a x := by
    by_cases h0 : w.root j₀ j x = 0
    · simp [h0]
    · have eq : Z x = R.extend a x := by
        have h := congrArg (fun z : Fiber n => (w.root j₀ j x ^ 2)⁻¹ • z) hz.symm
        simpa only [inv_smul_smul₀ (pow_ne_zero 2 h0)] using h
      rw [eq]
  rw [he]
  by_cases hx : x ∈ Ω
  · rw [w.root_on j₀ j hx]
  · simp [Reader.extend,hx]

end DivisorNeighborhoods.Trace.Tensor
