module

public import Bridges.TraceZeroGraphV7
public import Bridges.TraceCutSmoothV7

/-!
# The smooth interior gradient in the Dirichlet norm

We localize the given smooth representative on compact subsets of Ω.
This only uses compactly supported tests in Ω and requires no smooth
extension of the representative across the boundary.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

open Coefficients Forms

/-- At an interior point, the ambient zero extension and the function on Ω
have the same differential in the restricted charts. -/
theorem diff_extendScalar {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] (Ω : TopologicalSpace.Opens X) (f : Ω → ℝ) (y : Ω) :
    letI := (OnOpen.pure n Ω).charted
    diff (H n) (extendScalar Ω f) y.val = diff (H n) f y := by
  let := (OnOpen.pure n Ω).charted
  let c := chartAt (H n) y
  have he : localFn (H n) (extendScalar Ω f) y.val =ᶠ[𝓝 (c y)] localFn (H n) f y := by
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source _ y))] with z hz
    change extendScalar Ω f ((chartAt (H n) y.val).symm z) = f (c.symm z)
    rw [← OnOpen.inverse Ω y hz]
    exact dite_eq_left (c.symm z).property
  exact he.fderiv_eq

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    {m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n))}
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (F : MetricFrame m Z)
variable {Ω : TopologicalSpace.Opens X} {f : Ω → ℝ} {u : Lp ℝ 2 μ × Lp Z 2 μ}

private theorem gradient_on_compact
    (hu : u ∈ dirichletGraph μ F.grad (Ω : Set X))
    (hf : SmoothRepresentative μ Ω (OnOpen.pure n Ω) u.1 f)
    {K : Set X} (hk : IsCompact K) (hi : K ⊆ Ω) :
    ∀ᵐ x ∂μ, x ∈ K → u.2 x = (InnerProductSpace.toDual ℝ Z).symm
      ((diff (H n) (extendScalar Ω f) x).comp (F.frame x)) := by
  let := Gluing.real_manifold (H n) X
  let := (OnOpen.pure n Ω).charted
  let b := extendScalar Ω f
  have hb (y : Ω) : b y.val = f y := dite_eq_left y.property
  have hsmooth : ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ b (Ω : Set X) := by
    intro x hx
    exact (OnOpen.smooth_ambient Ω (g := b) ⟨x,hx⟩ (hf.1 _)
      (Eventually.of_forall hb)).contMDiffWithinAt
  obtain ⟨χ,hχ,hc,hs,h1,_⟩ := Primitive.cutoff_inside (E := H n) hk Ω.isOpen hi
  let g : smoothTests (H n) X := ⟨⟨χ,hχ⟩,hc⟩
  have ht : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (fun y => χ y * b y) := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ y).mul (hsmooth.contMDiffAt (Ω.isOpen.mem_nhds (hs hy)))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz,Pi.zero_apply,zero_mul]
  let t : smoothTests (H n) X :=
    ⟨⟨_,ht⟩,HasCompactSupport.mul_right (f' := b) (show HasCompactSupport χ from hc)⟩
  let a := CutoffField.scalar μ ℝ g.val.contMDiff.continuous g.property
  let c := CutoffField.scalar μ Z g.val.contMDiff.continuous g.property
  let d := F.firstField g
  let v := c.mul u.2 + d.mul u.1
  have h' : (a.mul u.1,v) ∈ dirichletGraph μ F.grad (Ω : Set X) :=
    cut_in_graph F g (b := u.1) (v := u.2) hu
  have hcut : ∀ᵐ x ∂μ, x ∈ Ω → a.mul u.1 x = t.val x := by
    filter_upwards [a.ae u.1,hf.2] with x hx he
    intro hΩ
    rw [hx,he hΩ]
    change χ x * f ⟨x,hΩ⟩ = χ x * b x
    rw [hb ⟨x,hΩ⟩]
  filter_upwards [gradient_interior F Ω.isOpen h' t hcut,Lp.coeFn_add (c.mul u.2) (d.mul u.1),
    c.ae u.2,d.ae u.1] with x hv hsum hm hd
  intro hx
  have e : localFn (H n) g.val x =ᶠ[𝓝 (chartAt (H n) x x)] fun _ => (1 : ℝ) :=
    Coordinates.pull_eventually (H n) x (h1 x hx)
  have he : diff (H n) g.val x = 0 := by rw [diff,e.fderiv_eq,fderiv_const_apply]
  have hvx : v x = u.2 x := by
    dsimp only [v]
    rw [hsum,Pi.add_apply,hm,hd]
    change χ x • u.2 x + u.1 x • gradientField F.frame g x = _
    simp [(h1 x hx).self_of_nhds,gradientField,he]
  have et : ∀ᶠ y in 𝓝 x, t.val y = b y := by
    filter_upwards [h1 x hx] with y hy
    change χ y * b y = b y
    rw [hy,one_mul]
  have het : localFn (H n) t.val x =ᶠ[𝓝 (chartAt (H n) x x)] localFn (H n) b x :=
    Coordinates.pull_eventually (H n) x et
  rw [← hvx,hv (hi hx),gradientField,diff,het.fderiv_eq]
  rfl

/-- The second component in the Dirichlet space is the gradient of the
given smooth function almost everywhere in Ω. -/
theorem gradient_of_smooth
    (hu : u ∈ dirichletGraph μ F.grad (Ω : Set X))
    (hf : letI := (OnOpen.pure n Ω).charted
          ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (he : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, u.1 x = f ⟨x,hx⟩) :
    ∀ᵐ x ∂μ, x ∈ Ω → u.2 x = (InnerProductSpace.toDual ℝ Z).symm
      ((diff (H n) (extendScalar Ω f) x).comp (F.frame x)) := by
  let : SigmaCompactSpace Ω := VersionSeven.domain_sigma (H n) Ω.isOpen
  let K (i : ℕ) := (Subtype.val : Ω → X) '' compactCovering Ω i
  have hk (i : ℕ) : IsCompact (K i) :=
    (isCompact_compactCovering Ω i).image continuous_subtypeVal
  have hi (i : ℕ) : K i ⊆ Ω := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  filter_upwards [ae_all_iff.mpr fun i => gradient_on_compact F hu (f := f) ⟨hf,he⟩
    (hk i) (hi i)] with x hx
  intro hΩ
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show (⟨x,hΩ⟩ : Ω) ∈ ⋃ i, compactCovering Ω i by
    rw [iUnion_compactCovering]
    exact mem_univ _)
  exact hx i ⟨⟨x,hΩ⟩,hi,rfl⟩

variable (hF : ∀ x, Function.Bijective (F.frame x))

/-- The covector recovered from the graph gradient is the differential of
the interior representative. -/
theorem covector_of_smooth
    (hu : u ∈ dirichletGraph μ F.grad (Ω : Set X))
    (hf : letI := (OnOpen.pure n Ω).charted
          ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (he : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, u.1 x = f ⟨x,hx⟩) :
    ∀ᵐ x ∂μ, x ∈ Ω →
      F.covector hF x (u.2 x) = diff (H n) (extendScalar Ω f) x := by
  filter_upwards [gradient_of_smooth F hu hf he] with x hx
  intro hi
  rw [hx hi]
  change (InnerProductSpace.toDual ℝ Z ((InnerProductSpace.toDual ℝ Z).symm _)).comp _ = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext w
  exact congrArg (diff (H n) (extendScalar Ω f) x) ((F.coordinates hF x).apply_symm_apply w)

/-- Coefficient of the error form in Lemma 2.3 relative to the volume form,
for the smooth representative of a Dirichlet class. -/
theorem densityOp_of_smooth [FiniteDimensional ℝ Z]
    (hu : u ∈ dirichletGraph μ F.grad (Ω : Set X))
    (hf : letI := (OnOpen.pure n Ω).charted
          ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f)
    (he : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, u.1 x = f ⟨x,hx⟩) :
    ∀ᵐ x ∂μ, x ∈ Ω → ∀ α : Piece (H n) 2,
      ⟪F.densityOp hF x α (u.2 x),u.2 x⟫_ℝ =
        (m.top x (put (first (diff (H n) (extendScalar Ω f) x)) *
          (put (conjugateDiff (diff (H n) (extendScalar Ω f) x)) *
            (put α * (m.ev x m.Ω) ^ (n-2))))).re / (n-2).factorial := by
  filter_upwards [covector_of_smooth F hF hu hf he] with x hx
  intro hi α
  rw [F.densityOp_apply,MetricFrame.errorDensity,hx hi]

end DivisorNeighborhoods.Trace.Tensor
