module

public import Bridges.TraceOpenMeasureV7
public import Bridges.TraceOpenMetricV7
public import Bridges.AtlasDensity

/-!
# The restricted real volume is the Kähler volume of the restricted form

The mixed real-to-complex coordinate maps agree as germs. Thus the
top exterior coefficient in each restricted real chart is the original
one, and the formula for the comap is precisely HasVolume on Ω.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.OnOpen
open Set Filter Kahler Exterior
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory ANNS.OrientedAtlasIntegral ANNS.ChapterIII ComplexTangent
local notation "Box" => ANNS.BoxFormStokes.Model
attribute [local instance] complexCharts complexStructure

variable (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] {Ω : TopologicalSpace.Opens X} (hΩ : Nonempty Ω)
    {r : ℕ} {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}

theorem patch_germ (i : I) {y : Box r} (hy : y ∈ (realCharts hΩ c i).target) :
    patch (H n) id (realCharts hΩ c i) ((realCharts hΩ c i).symm y) =ᶠ[𝓝 y]
      patch (H n) id (c i) ((c i).symm y) := by
  filter_upwards [(realCharts hΩ c i).open_target.eventually_mem hy] with z hz
  change chartAt (H n) ((realCharts hΩ c i).symm y) ((realCharts hΩ c i).symm z) =
    chartAt (H n) ((c i).symm y) ((c i).symm z)
  rw [forward Ω,real_inverse hΩ i hy,real_inverse hΩ i hz]

variable {n} (N : Kahler.Domain (H n) c (id : X → X))

include N in
theorem restrict_domain :
    Kahler.Domain (H n) (realCharts hΩ c) (id : Ω → Ω) := by
  constructor
  · intro i y hy
    exact (N.smooth i y hy.1).congr_of_eventuallyEq (patch_germ n hΩ i hy)
  · intro i y hy
    simp only [id_eq]
    rw [(patch_germ n hΩ i hy).fderiv_eq]
    exact N.regular i y hy.1

variable {k : Kahler.Background (H n) X} {κ : Kahler.Form (H n) Ω}

theorem top_eq (he : ∀ x : Ω, κ.toBackground.coeff x x = k.coeff x.val x.val)
    (i : I) {y : Box r} (hy : y ∈ (realCharts hΩ c i).target) :
    topIn id (realCharts hΩ c) (volumeField κ.toBackground id ((r+1)/2)) i y =
      topIn id c (volumeField k id ((r+1)/2)) i y := by
  unfold topIn volumeField background
  simp only [id_eq]
  rw [(patch_germ n hΩ i hy).fderiv_eq,he,real_inverse hΩ i hy]

variable [ChartedSpace (Box r) X] (C : OrientedCover c)
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {μ : Measure X}

theorem restrict_volume (hv : N.HasVolume C k μ)
    (he : ∀ x : Ω, κ.toBackground.coeff x x = k.coeff x.val x.val) :
    (restrict_domain hΩ N).HasVolume (oriented hΩ C) κ.toBackground
      (μ.comap (Subtype.val : Ω → X)) := by
  intro i u hu hk hs
  rw [restrict_tests hΩ hv i u hu hk hs]
  apply setIntegral_congr_fun (realCharts hΩ c i).open_target.measurableSet
  intro y hy
  dsimp only
  rw [N.coefficient_eq C _ i hy.1,
    (restrict_domain hΩ N).coefficient_eq (oriented hΩ C) _ i hy,top_eq hΩ he i hy]

/-- The two inputs relating Ω to X in the ambient-volume proof, with
the real charts, dimension and volume measure all inherited from X. -/
theorem restriction [SigmaCompactSpace X] (hk : k.IsKahler) (hv : N.HasVolume C k μ) :
    ∃ κ : Kahler.Form (H n) Ω, Tensor.Restriction k κ ∧
      (restrict_domain hΩ N).HasVolume (oriented hΩ C) κ.toBackground
        (μ.comap (Subtype.val : Ω → X)) := by
  obtain ⟨κ,hr,he⟩ := restrict_form Ω hk
  exact ⟨κ,hr,restrict_volume hΩ N C hv he⟩

end DivisorNeighborhoods.Trace.OnOpen
