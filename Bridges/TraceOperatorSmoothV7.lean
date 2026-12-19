module

public import Bridges.TraceOpenVolumeV7
public import Bridges.UniqueVolume

/-!
# Smooth real coordinates and the density in Lemma 2.1

Apply the inverse function theorem to the mixed patches of the given
real integration atlas. Smoothness of the density comes from the same
volume field used for the integration rule.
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

open MeasureTheory ANNS.ChapterIII ComplexTangent ANNS.OrientedAtlasIntegral
open scoped NNReal ENNReal Classical
local notation "Box" => ANNS.BoxFormStokes.Model
variable {r n : ℕ} {X : Type} [TopologicalSpace X] {I : Type}
    {c : I → OpenPartialHomeomorph X (Box r)} {Ω : TopologicalSpace.Opens X}

variable [ChartedSpace (H n) X]
    (N : Kahler.Domain (H n) c (id : X → X))

include N in
theorem coord_smooth (i : I) :
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ,Box r) ∞ (c i) (c i).source := by
  intro x hx
  let d := chartAt (H n) x
  let e := (c i).symm.trans d
  have hx' : x ∈ d.source := mem_chart_source _ _
  have ht : d x ∈ e.target := ⟨d.map_source hx',by
    change d.symm (d x) ∈ (c i).source
    rwa [d.left_inv hx']⟩
  have he : e.symm (d x) = c i x := congrArg (c i) (d.left_inv hx')
  have hy := (c i).map_source hx
  have hs : ContDiffAt ℝ ∞ e (c i x) := by
    have h := N.smooth i _ hy
    rw [(c i).left_inv hx] at h
    exact h
  have hr : Function.Bijective (fderiv ℝ e (c i x)) := by
    have h := N.regular i _ hy
    rw [(c i).left_inv hx] at h
    exact h
  let T := (LinearEquiv.ofBijective (fderiv ℝ e (c i x)).toLinearMap hr).toContinuousLinearEquiv
  have hf : HasFDerivAt e T.toContinuousLinearMap (c i x) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hi : ContDiffAt ℝ ∞ e.symm (d x) :=
    e.contDiffAt_symm (f₀' := T) ht (he.symm ▸ hf) (he.symm ▸ hs)
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  exact ⟨(c i).continuousAt hx,hi.contDiffWithinAt⟩

include N in
theorem inverse_smooth (i : I) :
    ContMDiffOn 𝓘(ℝ,Box r) 𝓘(ℝ,H n) ∞ (c i).symm (c i).target := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  exact ⟨(c i).continuousAt_symm hy,(N.smooth i y hy).contDiffWithinAt⟩

variable [ChartedSpace (Box r) X] (C : OrientedCover c)
    {k : Kahler.Background (H n) X}

def density (c : I → OpenPartialHomeomorph X (Box r)) (k : Kahler.Background (H n) X)
    (i : I) (y : Box r) : ℝ≥0 := (topIn id c (volumeField k id n) i y).re.toNNReal

variable [IsManifold 𝓘(ℂ,H n) ∞ X] [MeasurableSpace X] [T2Space X] [LocallyCompactSpace X]
    {μ : Measure X} (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1)
    (hv : N.HasVolume C k μ)
include hk hd hv

theorem density_spec (i : I) {z : Box r} (hz : z ∈ (c i).target) :
    0 < density c k i z ∧ ((density c k i z : ℝ) : ℂ) = topIn id c (volumeField k id n) i z := by
  have he : Module.finrank ℂ (H n) = n := by simp [H]
  have hp := N.volume_pos C (by rw [he]; simpa using hd) continuous_id hk hv i z hz
  rw [he] at hp
  have hr := (N.frames C).reference_real C (coframes k (LinearEquiv.refl ℂ (H n)) id) hd i hz
  rw [reference_eq,Fintype.card_fin,N.coefficient_eq C _ i hz] at hr
  unfold density
  exact ⟨Real.toNNReal_pos.mpr hp,Complex.ext (Real.coe_toNNReal _ hp.le) hr.symm⟩

theorem density_smooth (i : I) :
    ContDiffOn ℝ ∞ (fun z => (density c k i z : ℝ)) (c i).target := by
  have h := (N.frames C).smooth_part (N.d_volume C continuous_id hk n) (r+1) i
  rw [PointFrames.component_chart] at h
  let L := ANNS.ExteriorPairing.evaluate (F := ℂ) (ANNS.BoxFormStokes.frame r)
  have hs := (L.restrictScalars ℝ).contDiff.comp_contDiffOn h
  apply (Complex.reCLM.contDiff.comp_contDiffOn hs).congr
  intro z hz
  have ht := congrArg Complex.re (density_spec N C hk hd hv i hz).2
  rw [← N.coefficient_eq C _ i hz] at ht
  exact ht

end DivisorNeighborhoods.Trace.OnOpen
