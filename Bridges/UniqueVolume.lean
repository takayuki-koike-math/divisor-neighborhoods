module

public import Bridges.VolumeTransport
public import Bridges.KahlerVolume

/-!
# Uniqueness of the volume of a Kähler form

A measure satisfying the test formula in any one oriented atlas has
the formula in every chart that presents the same positive volume.
In particular a refinement adapted to a level set uses the same measure.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory Exterior OrientedAtlasIntegral
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] {c : A → OpenPartialHomeomorph X (Box n)}
    {d : B → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] [MeasurableSpace X] {ν ρ : Measure X}
    {k : Background E M} {Ω : Form E M}

section
variable [ChartedSpace (Box n) X] (U : Domain E c p) (C : OrientedCover c)

namespace Domain

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
theorem charts (hd : 2 * Module.finrank ℂ E = n+1) (hv : U.HasVolume C k ν) :
    VolumeCharts c volume ν (topIn p c (volumeField k p (Module.finrank ℂ E))) := by
  intro i u hc hk hs
  rw [hv i u hc hk hs]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro y hy
  dsimp only
  rw [U.coefficient_eq C _ i hy,show (n+1)/2 = Module.finrank ℂ E by omega]

omit [MeasurableSpace X] in
include U C in
theorem continuous_volume (hp : Continuous p) (hk : k.IsKahler) (m : ℕ) (i : A) :
    ContinuousOn (topIn p c (volumeField k p m) i) (c i).target := by
  apply ((U.frames C).chart_continuous (U.d_volume C hp hk m) i).congr
  exact fun y hy => (U.coefficient_eq C _ _ hy).symm

theorem volume_pos [T2Space X] [LocallyCompactSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (hd : 2 * Module.finrank ℂ E = n+1) (hp : Continuous p) (hk : k.IsKahler)
    (hv : U.HasVolume C k ν) (i : A) (y : Box n) (hy : y ∈ (c i).target) :
    0 < (topIn p c (volumeField k p (Module.finrank ℂ E)) i y).re := by
  have h0 := (U.charts C hd hv).nonneg (U.continuous_volume C hp hk _) i hy
  refine lt_of_le_of_ne h0 ?_
  intro h
  let b := (Module.finBasis ℂ E).equivFun
  have he : 2 * Fintype.card (Fin (Module.finrank ℂ E)) = n+1 := by simpa using hd
  have hr := (U.frames C).reference_real C (coframes k b p) he i hy
  have hn := (U.frames C).reference_ne C (coframes k b p) he i hy
  rw [reference_eq,Fintype.card_fin,U.coefficient_eq C _ i hy] at hr hn
  exact hn (Complex.ext h.symm hr)

end Domain
end

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [BorelSpace X]

namespace Form

/-- Test the very same measure in any other positive real atlas. -/
theorem IsVolume.on_charts [ChartedSpace (Box n) X] (hv : Ω.IsVolume p ν)
    (D : OrientedCover d) (V : Domain E d p) (hp : Continuous p)
    (hd : 2 * Module.finrank ℂ E = n+1)
    (hq : ∀ j y, y ∈ (d j).target →
      0 < (topIn p d (volumeField Ω.toBackground p (Module.finrank ℂ E)) j y).re) :
    VolumeCharts d volume ν (topIn p d (volumeField Ω.toBackground p (Module.finrank ℂ E))) := by
  have hc := V.continuous_volume D hp Ω.isKahler (Module.finrank ℂ E)
  obtain ⟨hf,ho,m,he,A,cs,im,c,C,U,h⟩ := hv
  have heq : m = n := by omega
  subst m
  exact VolumeCharts.transport C U V (U.charts C hd h)
    (U.continuous_volume C hp Ω.isKahler _) hc (U.volume_pos C hd hp Ω.isKahler h) hq

theorem IsVolume.unique (hv : Ω.IsVolume p ν) (hr : Ω.IsVolume p ρ)
    (hp : Continuous p) : ν = ρ := by
  have : IsFiniteMeasure ρ := hr.1
  obtain ⟨hf,ho,n,hd,A,cs,im,c,C,U,h⟩ := hv
  have hq := U.volume_pos C hd hp Ω.isKahler h
  exact VolumeCharts.unique C (U.charts C hd h) (hr.on_charts C U hp hd hq)

theorem exists_unique_volume (Ω : Form E M) [Nonempty X] (hn : 1 ≤ Module.finrank ℂ E)
    (hp : Topology.IsOpenEmbedding p) {K : Set M} (hK : IsCompact K) (hi : ∀ x, p x ∈ K) :
    ∃! ν : Measure X, Ω.IsVolume p ν := by
  obtain ⟨ν,hν⟩ := Ω.exists_volume hn hp hK hi
  exact ⟨ν,hν,fun _ h => h.unique hν hp.continuous⟩

end Form
end DivisorNeighborhoods.Kahler
