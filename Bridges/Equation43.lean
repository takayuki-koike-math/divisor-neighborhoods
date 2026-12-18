module

public import Bridges.SublevelMass

/-!
# Equations (4.2) and (4.3) on the original punctured neighborhood

No auxiliary atlas, partition, cutoff, or boundary integral identity
is assumed. No smoothness condition on the outer boundary is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Set Filter MeasureTheory Kahler
open scoped Topology ContDiff Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {U Y : Set M} {u : M → ℝ}

namespace VersionSeven

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] in
theorem domain_sigma (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (ho : IsOpen U) :
    SigmaCompactSpace (↥U) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace (↥U) := ho.locallyCompactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  infer_instance

theorem equation_4_3 (Ω : Form E M) (hn : 2 ≤ Module.finrank ℂ E)
    (hY : IsClosed Y) (hU : IsOpen U) (hne : (U \ Y).Nonempty) (hK : IsCompact (closure U))
    (hu : SmoothPsh E u (U \ Y)) (hz : OuterZero u U Y) (ht : Tendsto u (punctured Y) atTop) :
    let X := ↥(U \ Y)
    letI : SigmaCompactSpace X := domain_sigma E (hU.sdiff hY)
    letI : MeasurableSpace X := borel X
    let p : X → M := Subtype.val
    (∃! ν : Measure X, Ω.IsVolume p ν) ∧
    ∀ ν : Measure X, Ω.IsVolume p ν → ∀ t : ℝ, 0 < t → RegularValue E u (U \ Y) t →
      (∃! F : ℂ, Ω.HasDNFS p u t F) ∧
      IntegrableOn (Ω.squareCoefficient u ∘ p) {x | u (p x) < t} ν ∧
      ∀ F : ℂ, Ω.HasDNFS p u t F →
        F = Complex.ofReal (∫ x in {z | u (p z) < t}, Ω.squareCoefficient u (p x) ∂ν) ∧
        0 ≤ F.re ∧ ENNReal.ofReal F.re = Ω.sublevelMass p u ν t ∧
        (F = 0 → ∀ x ∈ levelSet u (U \ Y) t, TangentialZero E u x) := by
  let X := ↥(U \ Y)
  let : SigmaCompactSpace X := domain_sigma E (hU.sdiff hY)
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : Nonempty X := hne.to_subtype
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace X := (hU.sdiff hY).locallyCompactSpace
  let p : X → M := Subtype.val
  have hp : Topology.IsOpenEmbedding p := (hU.sdiff hY).isOpenEmbedding_subtypeVal
  have hu' : Regular E p u := fun x => hu.at_point (hU.sdiff hY) x.property
  have hpos := fun x : X => hu.semipos (p x) x.property
  refine ⟨Ω.exists_unique_volume (by omega) hp hK (fun x => subset_closure x.property.1),?_⟩
  intro ν hv t hpt hr
  have hr' : ∀ x, u (p x) = t → Kahler.diff E u (p x) ≠ 0 :=
    fun x hx => hr _ ⟨x.property,hx⟩
  obtain ⟨K,hs,hl⟩ := hz.support_test hY hU hK ht hpt (Module.finrank ℂ E) Ω.toBackground
  have H := hv.dnfs hp.continuous hn hu' hr' hs hl
  obtain ⟨F,hF⟩ := H.exists
  refine ⟨H,(hF.integral hv hp.continuous hn hu').1,?_⟩
  intro G hG
  have hval := hG.eq_mass hv hp.continuous hn hu' hpos
  refine ⟨(hG.integral hv hp.continuous hn hu').2,hval.2.1,hval.2.2,?_⟩
  rintro rfl z hz'
  exact hG.flat hp.continuous hn hu' hpos hr' ⟨z,hz'.1⟩ hz'.2

end VersionSeven
end DivisorNeighborhoods
