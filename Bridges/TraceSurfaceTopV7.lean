module

public import Bridges.TraceSurfaceSquareV7
public import Bridges.LectureOrientation
public import Bridges.CenteredBounds

/-!
# The square of the Chern form in surface coordinates

In complex dimension two the wedge square of a two-form is determined
by its coefficient relative to the Kähler volume. The coefficient is
the same in any chart through the evaluation point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface
open ANNS.ScalarExteriorProduct ANNS.ChapterIII ComplexTangent Kahler Exterior Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 5400

private def realBasis : Module.Basis (Fin 4) ℝ (H 2) :=
  Module.finBasisOfFinrankEq ℝ (H 2) (by
    rw [← Module.finrank_mul_finrank ℝ ℂ (H 2),Complex.finrank_real_complex]
    simp [H])

variable {r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X] {μ : Measure X}
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ,ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Background (H 2) X}
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H 2)))

/-- The normalization of the model's top coefficient determines the
wedge square of any two-form at the center of a chart. -/
theorem scalar_square (x : X) (α : Piece (H 2) 2) :
    put α * put α = m.top x (put α * put α) • divided (put (k.coeff x x)) 2 := by
  let b := k.frame (LinearEquiv.refl ℂ (H 2)) x
  have hvol : vol b = divided (put (k.coeff x x)) 2 := by
    rw [vol,Fintype.card_fin,k.frame_spec]
  have hnorm : m.top x (vol b) = 1 := by
    have h := m.normal x
    rw [Fintype.card_fin,m.kahler,id_eq] at h
    exact hvol.symm ▸ h
  have hm : ∃ z : ℂ, put α * put α = z • vol b := by
    have hv := volume_witness b
    rw [Fintype.card_fin] at hv
    obtain ⟨v,_,he,_⟩ := hv
    have hn := top_nonzero b realBasis (by rw [Fintype.card_fin])
    rw [he,part_put] at hn
    refine ⟨wedge α α realBasis / v realBasis,?_⟩
    rw [he,put_mul,← map_smul]
    exact congrArg put (top_multiple realBasis (wedge α α) v hn)
  obtain ⟨z,hz⟩ := hm
  rw [hz,map_smul,hnorm,smul_eq_mul,mul_one,hvol]

variable [IsManifold 𝓘(ℂ,H 2) ∞ X]

/-- Pull the square and volume to the chart centered at y, then use
injectivity of pullback by the differential of the chart transition. -/
theorem chart_square (x y : X) (hy : y ∈ (chartAt (H 2) x).source)
    (α : Piece (H 2) 2) (v : m.B)
    (he : m.ev y v = put (α.compContinuousLinearMap (change (H 2) y x))) :
    put α * put α = m.top y (m.ev y (v*v)) • divided (put (k.coeff x y)) 2 := by
  let F := change (H 2) y x
  obtain ⟨G,hG⟩ := F.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (change_surjective hy))
  apply pull_injective F (LinearMap.toContinuousLinearMap G) (ContinuousLinearMap.coe_injective hG)
  have hw : pull F (put (k.coeff x y)) = put (k.coeff y y) := by
    rw [pull_put,← k.transport y x hy]
  rw [map_mul,map_smul,divided,map_smul,map_pow,hw,pull_put,map_mul,he]
  exact scalar_square m y _

omit [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X]
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ,ANNS.BoxFormStokes.Model r) ∞ X] in
/-- The volume has real values on every four-tuple of real vectors,
including in charts not centered at the evaluation point. -/
theorem chart_volume_real (k : Background (H 2) X) (x y : X)
    (hy : y ∈ (chartAt (H 2) x).source) (w : Fin 4 → H 2) :
    (part 4 (divided (put (k.coeff x y)) 2) w).im = 0 := by
  let b := k.frame (LinearEquiv.refl ℂ (H 2)) y
  let F := change (H 2) y x
  have hp : pull F (divided (put (k.coeff x y)) 2) = vol b := by
    rw [vol,Fintype.card_fin,k.frame_spec,divided,map_smul,map_pow,pull_put,← k.transport y x hy]
    rfl
  choose u hu using fun i => change_surjective hy (w i)
  have hw : F ∘ u = w := funext hu
  have he := congrArg (part 4) hp
  rw [part_pull] at he
  rw [← hw,← ContinuousAlternatingMap.compContinuousLinearMap_apply,he]
  have hd := ANNS.OrientedTopForm.eq_det_smulRight realBasis (part 4 (vol b)).toAlternatingMap
  have hv : part 4 (vol b) u = realBasis.det u • part 4 (vol b) realBasis :=
    congrArg (fun f => f u) hd
  rw [hv]
  simp [Kahler.volume_real b realBasis (by rw [Fintype.card_fin])]

end DivisorNeighborhoods.Trace.Surface
