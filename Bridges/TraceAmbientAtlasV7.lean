module

public import Bridges.TraceAmbientMeasureV7
public import Bridges.OrientedDomain
public import ANNS.ChapterIII.PureCharts

/-!
# Real charts and the Kähler volume on X in Theorem 1.1

Use the real windows already used for the relatively compact domains of
§4. On X keep a chart at every center, and glue the local measures of
ωⁿ/n! on their overlaps. The real atlas and measure are both outputs.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Ambient
open Set Filter Kahler MeasureTheory
open ANNS.OrientedAtlasIntegral
open scoped Topology Manifold ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 190000

local notation "Box" => ANNS.BoxFormStokes.Model

open ANNS.ChapterIII.ComplexTangent

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (H n) X]

/-- The real integration data constructed from the complex charts. -/
structure Realization (k : Background (H n) X) (r : ℕ) where
  charts : ChartedSpace (Box r) X
  smooth : letI := charts
    IsManifold 𝓘(ℝ,Box r) ∞ X
  c : X → OpenPartialHomeomorph X (Box r)
  cover : letI := charts
    OrientedCover c
  domain : Domain (H n) c (id : X → X)
  μ : Measure X
  finite : IsFiniteMeasureOnCompacts μ
  volume : letI := charts
    domain.HasVolume cover k μ

variable [Nonempty X] [SigmaCompactSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    {k : Background (H n) X}

theorem realize (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) :
    Nonempty (Realization k r) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let b := LinearEquiv.refl ℂ (H n)
  let W := fun z => (window_exists k b hd z).some
  have hp : Topology.IsOpenEmbedding (id : X → X) := .id
  let c := fun i => (W i).chart hp
  have hc (x : X) : x ∈ (c x).source := ((W x).source hp).mpr (W x).center
  let cs : ChartedSpace (Box r) X := ⟨range c,c,hc,fun x => mem_range_self x⟩
  have hman : IsManifold 𝓘(ℝ,Box r) ∞ X := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ((W i).transition hp (W j)).mono (fun _ h => h.1)
  have hs (i : X) : c i ∈ IsManifold.maximalAtlas 𝓘(ℝ,Box r) ∞ X :=
    IsManifold.subset_maximalAtlas (show c i ∈ range c from mem_range_self i)
  have N : Domain (H n) c (id : X → X) :=
    ⟨fun i _ hy => (W i).smooth_patch hp hy (mem_chart_source _ _),
     fun i _ hy => (W i).regular hp hy⟩
  have hv : Domain.BoundedVolume k id c (Fintype.card (Fin n)) := by
    constructor
    · intro i y hy
      have he : topIn id c (volumeField k id (Fintype.card (Fin n))) i y =
          localVolume k (Fintype.card (Fin n)) i (W i).T ((c i).symm y) :=
        (W i).volume_chart hp hy
      rw [he]
      exact (W i).bound _ ((W i).image hp hy)
    · intro i
      refine ⟨(W i).radius,fun y hy => ?_⟩
      have h := (W i).small _ ((W i).image hp hy)
      rw [← (W i).center_patch hp hy,(W i).T.symm_apply_apply] at h
      exact h
  have C := N.oriented hs (fun x => ⟨x,hc x⟩) (a := volumeField k id (Fintype.card (Fin n)))
    (fun i y hy => (hv.bounds i y hy).1)
  obtain ⟨μ,hμ,_,hvol⟩ := measure C hc (N.positive_density C b hd continuous_id hk hv)
  refine ⟨⟨cs,hman,c,C,N,μ,hμ,?_⟩⟩
  unfold Domain.HasVolume
  rw [show (r+1)/2 = Fintype.card (Fin n) by omega]
  exact hvol

end DivisorNeighborhoods.Trace.Ambient
