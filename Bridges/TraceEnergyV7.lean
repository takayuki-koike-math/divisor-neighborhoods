module

public import Bridges.TraceMultipliersV7
public import Bridges.TraceExhaustionV7

/-!
# Local Dirichlet spaces and the error integral in Lemmas 2.2 and 2.3

Use the closed space of zero-extended gradients for each intersection
of Ω with a coordinate neighborhood. The same pointwise pairing acts
on the gradients of the regularized solutions and on the weak limit.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open Set Filter Kahler Exterior MeasureTheory ANNS.ChapterIII ComplexTangent
open scoped Topology InnerProductSpace Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (grad : smoothTests (H n) X →ₗ[ℝ] B) (O : Set X)

/-- Closed space of gradients of the zero-extended test functions
supported in O. In Lemma 2.3 we use O = Ω ∩ Vⱼ separately for each j. -/
def localGradients : Submodule ℝ B :=
  (grad.comp (testsIn (H n) O).subtype).range.topologicalClosure

instance localGradients.complete [CompleteSpace B] : CompleteSpace (localGradients grad O) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def localTest : testsIn (H n) O →ₗ[ℝ] localGradients grad O :=
  (grad.comp (testsIn (H n) O).subtype).codRestrict _ (fun v =>
    subset_closure (show grad v.val ∈ (grad.comp (testsIn (H n) O).subtype).range from
      ⟨v,rfl⟩))

theorem localTest_dense : DenseRange (localTest grad O) := by
  intro v
  rw [Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
  apply closure_mono _ (show v.val ∈ closure
    (Set.range (grad.comp (testsIn (H n) O).subtype)) from v.property)
  rintro _ ⟨u,rfl⟩
  exact ⟨localTest grad O u,⟨u,rfl⟩,rfl⟩

/-- The cutoff gradient belongs to the completed local energy space
as soon as the test pairs approximate the cutoff in the graph norm. -/
theorem localGradients.member [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {u : Lp ℝ 2 μ × B}
    (hu : u ∈ dirichletGraph μ grad O) : u.2 ∈ localGradients grad O := by
  suffices h : (dirichletGraph μ grad O : Set (Lp ℝ 2 μ × B)) ⊆
      Prod.snd ⁻¹' (localGradients grad O : Set B) by exact h hu
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage continuous_snd)
  rintro _ ⟨v,hv,rfl⟩
  exact (localTest grad O ⟨v,hv⟩).property

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {Ω : TopologicalSpace.Opens X} (s : SteinCover n Ω)

open Classical in
/-- The field corresponding to ddᶜφⱼ in the error integral. Restrict
to Ω before extending by zero, since the weights sum to one near Ω. -/
def weightOperator (A : Ω → Piece (H n) 2 →ₗ[ℝ] (Z →L[ℝ] Z)) (j : s.ι) (x : X) :
    Z →L[ℝ] Z :=
  if hx : x ∈ Ω then A ⟨x,hx⟩ (s.weights.errorForm j ⟨x,hx⟩) else 0

/-- The pointwise contraction of a two-form against the two gradient
slots in df ∧ dᶜf ∧ ddᶜφ ∧ Bω. Measurability and bounds are needed only
for the finitely many ddᶜφⱼ. The frame can change across charts. -/
structure ErrorPairing (μ : Measure X) (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  coeff : Ω → Piece (H n) 2 →ₗ[ℝ] (Z →L[ℝ] Z)
  meas : ∀ j, AEStronglyMeasurable (weightOperator s coeff j) μ
  bound : ∀ j, ∃ L, ∀ x, ‖weightOperator s coeff j x‖ ≤ L

namespace ErrorPairing
variable {s} (A : ErrorPairing s μ Z)

def field (j : s.ι) : CutoffField.Bounded μ Z Z where
  op := weightOperator s A.coeff j
  meas u := by
    have hc : Continuous (fun a : (Z →L[ℝ] Z) × Z => a.1 a.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable ((A.meas j).prodMk (Lp.aestronglyMeasurable u))
  bound := by
    obtain ⟨L,hL⟩ := A.bound j
    exact ⟨L,fun x y => ((weightOperator s A.coeff j x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))⟩

def term (z : Lp Z 2 μ) (j : s.ι) : ℝ := ⟪(A.field j).mul z,z⟫_ℝ

omit [OpensMeasurableSpace X] [CompleteSpace Z] in
theorem integral (z : Lp Z 2 μ) (j : s.ι) :
    A.term z j = ∫ x, ⟪(A.field j).op x (z x),z x⟫_ℝ ∂μ := by
  rw [term,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(A.field j).ae z] with x hx
  rw [hx]

omit [OpensMeasurableSpace X] [CompleteSpace Z] in
theorem integrable (z : Lp Z 2 μ) (j : s.ι) :
    Integrable (fun x => ⟪(A.field j).op x (z x),z x⟫_ℝ) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) ((A.field j).mul z) z).congr
  filter_upwards [(A.field j).ae z] with x hx
  simp only [hx]

omit [OpensMeasurableSpace X] [CompleteSpace Z] in
theorem cancellation (z : Lp Z 2 μ) : ∑ j, A.term z j = 0 := by
  simp_rw [A.integral]
  rw [← integral_finsetSum _ (fun j _ => A.integrable z j)]
  have hs (x : X) : ∑ j, (A.field j).op x = 0 := by
    by_cases h : x ∈ Ω
    · simp only [field,weightOperator,dite_eq_left h,← map_sum]
      have he := congrFun s.weights.cancellation (⟨x,h⟩ : Ω)
      rw [Finset.sum_apply,Pi.zero_apply] at he
      rw [he,map_zero]
    · simp [field,weightOperator,h]
  simp_rw [← sum_inner,← sum_apply,hs]
  simp

variable (d : smoothTests (H n) X →ₗ[ℝ] Lp Z 2 μ)

def form (j : s.ι) :
    let V := localGradients d ((Ω : Set X) ∩ (s.V j : Set X))
    V →L[ℝ] V →L[ℝ] ℝ :=
  let i := (localGradients d ((Ω : Set X) ∩ (s.V j : Set X))).subtypeL
  (i.precomp ℝ).comp ((innerSL ℝ).comp ((A.field j).mul.comp i))

omit [OpensMeasurableSpace X] [CompleteSpace Z] in
theorem form_eq (j : s.ι) (v : localGradients d ((Ω : Set X) ∩ (s.V j : Set X))) :
    A.form d j v v = A.term v.val j := rfl

end ErrorPairing

variable [IsFiniteMeasureOnCompacts μ] [T2Space X] [SigmaCompactSpace X]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    (F : MetricFrame m Z)

open CutoffField

/-- A statement for weak gradients. No pointwise differentiability
of the solution is needed for the replacement on supp φⱼ. -/
theorem MetricFrame.grad_cut_ae (j : s.ι) (u : Lp ℝ 2 μ × Lp Z 2 μ) :
    ∀ᵐ x ∂μ, x ∈ tsupport (s.weights.φ j) →
      ((F.operators s j).cut u).2 x = u.2 x := by
  let f : smoothTests (H n) X := ⟨⟨s.χ j,s.smooth j⟩,(s.support j).1⟩
  let χ := scalar μ Z (s.smooth j).continuous (s.support j).1
  filter_upwards [Lp.coeFn_add (χ.mul u.2) ((F.firstField f).mul u.1),
    χ.ae u.2,(F.firstField f).ae u.1] with x hsum hχ hf
  intro hx
  have he := s.one j x hx
  have hh : localFn (H n) f.val x =ᶠ[𝓝 (chartAt (H n) x x)] fun _ => (1 : ℝ) :=
    Coordinates.pull_eventually (H n) x he
  have hd : diff (H n) f.val x = 0 := by rw [diff,hh.fderiv_eq,fderiv_const_apply]
  change (χ.mul u.2 + (F.firstField f).mul u.1 : Lp Z 2 μ) x = _
  rw [hsum,Pi.add_apply,hχ,hf]
  change s.χ j x • u.2 x + u.1 x • gradientField F.frame f x = _
  simp [he.self_of_nhds,gradientField,hd]

variable {s} (A : ErrorPairing s μ Z)

/-- On the support of the weight the two weak gradients coincide.
Off this support the coefficient of the error integral vanishes. -/
theorem ErrorPairing.cut (j : s.ι) (u : Lp ℝ 2 μ × Lp Z 2 μ) :
    A.term ((F.operators s j).cut u).2 j = A.term u.2 j := by
  rw [A.integral,A.integral]
  apply integral_congr_ae
  filter_upwards [F.grad_cut_ae s j u] with x hx
  by_cases h : x ∈ tsupport (s.weights.φ j)
  · rw [hx h]
  · have hv : (A.field j).op x = 0 := by
      by_cases hΩ : x ∈ Ω
      · have hz : s.weights.errorForm j ⟨x,hΩ⟩ = 0 :=
          levi_of_zero (notMem_tsupport_iff_eventuallyEq.mp h)
        simp [ErrorPairing.field,weightOperator,hΩ,hz]
      · simp [ErrorPairing.field,weightOperator,hΩ]
    simp [hv]

end DivisorNeighborhoods.Trace
