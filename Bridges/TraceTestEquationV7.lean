module

public import Bridges.TraceTestMetricV7
public import Bridges.TraceTestSublevelsV7

/-!
# Deriving the interior equation on a regular sublevel in Lemma 2.3
-/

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

open Coefficients Forms
variable {n : ℕ}

open MetricFrame

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Ω : TopologicalSpace.Opens X}
    [ChartedSpace (H n) Ω] [IsManifold 𝓘(ℂ,H n) ∞ Ω]
    {κ : Kahler.Form (H n) Ω}
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    [SigmaCompactSpace Ω]
variable {rX : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model rX) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model rX) ∞ X]
    {IX : Type} {cX : IX → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model rX)}
    {CX : ANNS.OrientedAtlasIntegral.OrientedCover cX}
    {kX : Kahler.Background (H n) X}
    {mX : Kahler.Model CX (id : X → X) μ kX (LinearEquiv.refl ℂ (H n))}
variable {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) Ω]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Ω]
    {I : Type} {c : I → OpenPartialHomeomorph Ω (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    (m : Kahler.Model C (id : Ω → Ω) (μ.comap (Subtype.val : Ω → X))
      κ.toBackground (LinearEquiv.refl ℂ (H n)))

def interiorLaplace (κ : Kahler.Form (H n) Ω) (f : Ω → ℝ) :=
  extendScalar Ω (fun y => (4 * Real.pi) * curvatureTrace κ.toBackground (levi (H n) f) y)

include m in
omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
private theorem test_laplace (hn : 1 ≤ n) (hr : Restriction kX κ)
    (t : smoothTests (H n) X) {S : Set X} (hs : tsupport (t.val : X → ℝ) ⊆ S) (hi : S ⊆ Ω)
    {b : Lp ℝ 2 μ} {f : Ω → ℝ} (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (hrep : ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X), y.val ∈ S → b y.val = f y) :
    (∫ x, t.val x * interiorLaplace κ f x ∂μ) = ⟪b,laplaceTest mX t⟫_ℝ := by
  let g := t.val ∘ (Subtype.val : Ω → X)
  obtain ⟨hg,he⟩ := hr.restrict_test hn t.val.contMDiff
  have hk : HasCompactSupport g := by
    have hc : IsCompact (Subtype.val ⁻¹' tsupport (t.val : X → ℝ) : Set Ω) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
        image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hs.trans hi)]
      exact t.property
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport _).preimage continuous_subtypeVal)
    exact fun y hy => subset_tsupport _ (show t.val y.val ≠ 0 from hy)
  let L := laplacian mX t
  have hz (x : X) (hx : x ∉ S) : L x = 0 :=
    lap_constant mX (notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h))
  have h₁ : (fun x => t.val x * interiorLaplace κ f x) =
      extendScalar Ω (fun y => g y * ((4 * Real.pi) *
        curvatureTrace κ.toBackground (levi (H n) f) y)) := by
    funext x
    by_cases h : x ∈ Ω <;> simp [interiorLaplace,extendScalar,h,g]
  have h₂ : (fun x => ⟪b x,laplaceTest mX t x⟫_ℝ) =ᵐ[μ]
      extendScalar Ω (fun y => b y.val * L y.val) := by
    filter_upwards [laplaceTest_ae (m := mX) t] with x hx
    rw [Real.inner_apply,hx]
    by_cases h : x ∈ Ω
    · rw [extendScalar,dite_eq_left h]
    · rw [extendScalar,dite_eq_right h,show laplacian mX t x = 0 from
        hz x (fun hS => h (hi hS)),mul_zero]
  rw [h₁,L2.inner_def,integral_congr_ae h₂,extendScalar_integral,extendScalar_integral,
    scalar_transfer m hn hg hk hf]
  apply integral_congr_ae
  filter_upwards [hrep] with y hy
  rw [he y,← laplace_coefficient mX hn t.val.contMDiff]
  change f y * L y.val = _
  by_cases h : y.val ∈ S
  · rw [hy h]
  · simp [hz y.val h]

variable {U : Set X} {P : SteinPotential n U} {rhs : Lp ℝ 2 μ}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame mX Z)

private theorem sublevel_test {k : ℕ} {v : P.space (localTest F.grad U) k}
    (hv : OnSublevel μ P rhs (localTest F.grad U) k v)
    {b : Lp ℝ 2 μ} (hb : (b,v.val.val) ∈ dirichletGraph μ F.grad (P.sublevel k))
    (t : smoothTests (H n) X) (hs : tsupport (t.val : X → ℝ) ⊆ P.sublevel k) :
    ⟪b,laplaceTest mX t⟫_ℝ = ∫ x in U, (4 * Real.pi * rhs x) * t.val x ∂μ := by
  let s : testsIn (H n) U := ⟨t,fun _ hx => (hs hx).1⟩
  have e := hv s hs
  have h : ⟪v.val.val,F.grad t⟫_ℝ = -⟪b,laplaceTest mX t⟫_ℝ :=
    F.green_graph (u := (b,v.val.val)) (Ω := ⟨P.sublevel k,P.sublevel_open k⟩) hb t
  apply neg_injective
  rw [← h]
  exact e

private theorem detect_interior {S : Set X} (hu : IsOpen U) (ho : IsOpen S) (hi : S ⊆ U)
    {B H₀ : X → ℝ} (hc : ContinuousOn B S) (hl : LocallyIntegrable H₀ μ)
    (he : ∀ t : smoothTests (H n) X, tsupport (t.val : X → ℝ) ⊆ S →
      (∫ x, t.val x * B x ∂μ) = ∫ x in U, H₀ x * t.val x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ S → (B - H₀) x = 0 := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  apply ho.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,H n)
    ((hc.locallyIntegrableOn ho.measurableSet).sub (hl.locallyIntegrableOn S))
  intro g hg hk hs
  let t : smoothTests (H n) X := ⟨⟨g,hg⟩,hk⟩
  have hiB : Integrable (fun x => g x • B x) μ := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
    · exact (hg.continuous.continuousOn.smul (hc.mono hs)).integrableOn_compact hk
    · exact fun x hx => subset_tsupport g (show g x ≠ 0 from fun h => hx (by simp [h]))
  simp only [Pi.sub_apply,smul_sub]
  rw [integral_sub hiB (hl.integrable_smul_left_of_hasCompactSupport hg.continuous hk),
    sub_eq_zero]
  refine (he t hs).trans ?_
  have he' : ∀ x, U.indicator (fun y => H₀ y * t.val y) x = g x • H₀ x := by
    intro x
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,smul_eq_mul,mul_comm]; rfl
    · have h0 : g x = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht => h (hi (hs ht))
      rw [indicator_of_notMem h,h0,zero_smul]
  rw [← integral_indicator hu.measurableSet]
  exact integral_congr_ae (Eventually.of_forall he')

include m in
/-- The test equation gives the ordinary trace of any smooth
representative on the open sublevel. No boundary term is involved. -/
theorem interior_equation (hn : 1 ≤ n) (hr : Restriction kX κ)
    (hi : U ⊆ Ω) {k : ℕ} {v : P.space (localTest F.grad U) k}
    (hv : OnSublevel μ P rhs (localTest F.grad U) k v)
    {b : Lp ℝ 2 μ} (hb : (b,v.val.val) ∈ dirichletGraph μ F.grad (P.sublevel k))
    {f : Ω → ℝ} (hf : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (hrep : ∀ᵐ y : Ω ∂μ.comap (Subtype.val : Ω → X),
      y.val ∈ P.sublevel k → b y.val = f y) :
    ∀ᵐ x ∂μ, x ∈ P.sublevel k →
      extendScalar Ω (curvatureTrace κ.toBackground (levi (H n) f)) x = rhs x := by
  let := Gluing.real_manifold (H n) X
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let S := P.sublevel k
  have hi' : S ⊆ Ω := fun _ hx => hi hx.1
  have ho := P.sublevel_open k
  let B := interiorLaplace κ f
  have hc : ContinuousOn B S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let y : S → Ω := fun z => ⟨z.val,hi' z.property⟩
    have hy : Continuous y := continuous_subtypeVal.subtype_mk _
    have e : S.domRestrict B = (fun z => (4 * Real.pi) *
        curvatureTrace κ.toBackground (levi (H n) f) (y z)) :=
      funext fun z => dite_eq_left (show z.val ∈ Ω from hi' z.property)
    rw [e]
    exact (trace_continuous m hn hf).comp hy
  let H₀ : X → ℝ := fun x => (4 * Real.pi) * rhs x
  have hl : LocallyIntegrable H₀ μ :=
    ((Lp.memLp rhs).locallyIntegrable (by norm_num)).continuous_mul continuous_const
  suffices he : ∀ᵐ x ∂μ, x ∈ P.sublevel k → (B - H₀) x = 0 by
    filter_upwards [he] with x hx
    intro hx'
    have h := sub_eq_zero.mp (show B x - H₀ x = 0 from hx hx')
    have hy : x ∈ Ω := hi' hx'
    rw [extendScalar,dite_eq_left hy]
    unfold B interiorLaplace at h
    rw [extendScalar,dite_eq_left hy] at h
    exact mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) h
  apply detect_interior (n := n) P.opened ho (fun _ hx => hx.1) hc hl
  intro t hs
  exact (test_laplace (mX := mX) m hn hr t hs hi' hf hrep).trans (sublevel_test F hv hb t hs)

variable {ι : Type*} [Fintype ι] {V₀ : ι → Set X} {w : LocalWeights n Ω V₀} {j : ι}
    {B : localGradients F.grad U →L[ℝ] localGradients F.grad U →L[ℝ] ℝ}

include m in
theorem BoundaryProblems.finite (hn : 1 ≤ n) (hr : Restriction kX κ) (hi : U ⊆ Ω)
    {J : localGradients F.grad U →L[ℝ] Lp ℝ 2 μ}
    (hJ : ∀ t, J (localTest F.grad U t) = testInclusion μ t.val)
    (q : BoundaryProblems μ κ w j U F.grad B P rhs) :
    Nonempty (FiniteProblems μ κ w j U F.grad B P rhs) := by
  refine ⟨⟨q,?_⟩⟩
  intro k v hv
  have hb := sublevel_graph hJ v
  have hrep := q.represents k v hv (J v.val) hb
  obtain ⟨g,hg,he,hd⟩ := (q.regular k v hv).extension
    ((P.sublevel_open k).preimage continuous_subtypeVal)
  have h := interior_equation m F hn hr hi hv hb hg (by
    filter_upwards [hrep] with y hy
    exact fun hx => (hy hx).trans (he hx).symm)
  filter_upwards [h] with x hx
  intro hS
  have hΩ : x ∈ Ω := hi hS.1
  specialize hx hS
  rw [extendScalar,dite_eq_left hΩ,curvatureTrace,
    hd (show (⟨x,hΩ⟩ : Ω) ∈ Subtype.val ⁻¹' P.sublevel k from hS)] at hx
  rw [extendScalar,dite_eq_left hΩ]
  exact hx

end DivisorNeighborhoods.Trace.Tensor
