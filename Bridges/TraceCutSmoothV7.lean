module

public import Bridges.TraceLaplacianProofV7

/-!
# Smooth representatives of the localized solution in Lemma 2.3

The restricted ANNS charts have the same centered germs on Ω as the
ambient charts. Thus χⱼ f is smooth on Ω in ambient coordinates,
including on each relatively compact Stein sublevel.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Filter Set MeasureTheory
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X]

/-- Read a scalar germ on Ω as a germ in the ambient manifold. -/
theorem OnOpen.smooth_ambient (Ω : TopologicalSpace.Opens X) {f : Ω → ℝ} {g : X → ℝ}
    (y : Ω) (hf : letI := (OnOpen.pure n Ω).charted
                  ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f y)
    (he : ∀ᶠ z in 𝓝 y, g z.val = f z) :
    ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g y.val := by
  apply (contMDiffAt_subtype_iff (x := y) (f := g)).mp
  rw [contMDiffAt_iff]
  let := (OnOpen.pure n Ω).charted
  have h : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ) ∞ (g ∘ Subtype.val : Ω → ℝ) y :=
    hf.congr_of_eventuallyEq he
  rw [contMDiffAt_iff] at h
  exact h

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {Ω : TopologicalSpace.Opens X}

/-- Multiplication by the cutoff of the Stein cover preserves interior
smoothness of the representative. No smoothness across ∂Ω is used. -/
theorem SteinCover.cut_smooth (s : SteinCover n Ω) (j : s.ι) {a : Lp ℝ 2 μ} {f : Ω → ℝ}
    (hf : SmoothRepresentative μ Ω (OnOpen.pure n Ω) a f) :
    ∃ g : X → ℝ, ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ g (Ω : Set X) ∧
      ∀ᵐ y ∂μ, y ∈ Ω → s.cutScalar j μ a y = g y := by
  let := (OnOpen.pure n Ω).charted
  let b := fun x : X => if hx : x ∈ Ω then f ⟨x,hx⟩ else 0
  have hb (y : Ω) : b y.val = f y := dite_eq_left y.property
  refine ⟨fun x => s.χ j x * b x,(s.smooth j).contMDiffOn.mul ?_,?_⟩
  · intro x hx
    exact (OnOpen.smooth_ambient Ω (g := b) ⟨x,hx⟩ (hf.1 _) (Eventually.of_forall hb)).contMDiffWithinAt
  filter_upwards [hf.2,s.cutScalar_ae j a] with x hx hc
  intro h
  rw [hc,hx h,hb ⟨x,h⟩]

end DivisorNeighborhoods.Trace
