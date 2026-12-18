module

public import Bridges.AtlasDensity
public import Bridges.RealCharts

/-!
# An oriented atlas with finite Kähler volume on the punctured domain

The finite subcover is taken on a compact ambient set, including the
divisor. After restriction, the resulting charts on the complement can
have noncompact closure there.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior ANNS Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {k : Background E M}

variable {X : Type} [TopologicalSpace X] [Nonempty X] {p : X → M}
    (hp : Topology.IsOpenEmbedding p) {m : ℕ} {z z' : M}

open ANNS.BoxFormStokes

variable [IsManifold 𝓘(ℂ,E) ∞ M]
open ANNS.OrientedAtlasIntegral MeasureTheory

theorem Window.volume_chart (W : Window k m n z) {y : BoxFormStokes.Model n}
    (hy : y ∈ (W.chart hp).target) :
    topIn p (fun _ : Unit => W.chart hp) (volumeField k p m) () y =
    localVolume k m z W.T (p ((W.chart hp).symm y)) := by
  let x := (W.chart hp).symm y
  let F := fderiv ℝ (patch E p (W.chart hp) (p x)) y
  let L := change E (p x) z
  have hx : p x ∈ (chartAt E z).source := W.inside (W.image hp hy)
  have ht : background k p x = pull L (put (k.coeff z (p x))) := by
    rw [background,k.transport (p x) z hx,pull_put]
  have ht' : volumeField k p m x = pull L (divided (put (k.coeff z (p x))) m) := by
    rw [volumeField,ht,divided,divided,map_smul,map_pow]
  change part (n+1) (pull F (volumeField k p m x)) (frame n) = _
  rw [ht',pull_comp,← W.factor hp hy,part_pull]
  rfl

variable [MeasurableSpace X] [BorelSpace X]

/-- All chart and measure inputs to the local calculus are constructed
from the open embedding and the background Kähler form. -/
theorem oriented_domain_bounded (b : E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hp : Topology.IsOpenEmbedding p) (hk : k.IsKahler)
    {K : Set M} (hK : IsCompact K) (hi : ∀ x, p x ∈ K) :
    ∃ (A : Type) (_ : Fintype A) (_ : ChartedSpace (BoxFormStokes.Model n) X)
      (_ : IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X)
      (c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n))
      (C : OrientedCover c) (U : Domain E c p) (ν : Measure X),
      IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧ U.HasVolume C k ν ∧
        Domain.BoundedVolume k p c (Fintype.card ι) := by
  classical
  let W := fun z => (window_exists k b hd z).some
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun z => (W z).region)
    (fun z => (W z).open_region) (fun z _ => mem_iUnion.mpr ⟨z,(W z).center⟩)
  let c := fun i : ↥S => (W i.val).chart hp
  have hc (x : X) : ∃ i, x ∈ (c i).source := by
    obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hS (hi x))
    exact ⟨⟨z,hz⟩,((W z).source hp).mpr hx⟩
  let : ChartedSpace (BoxFormStokes.Model n) X :=
    ⟨range c,fun x => c (hc x).choose,fun x => (hc x).choose_spec,
     fun x => mem_range_self _⟩
  have hman : IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ((W i.val).transition hp (W j.val)).mono (fun _ h => h.1)
  have hs (i : ↥S) : c i ∈ IsManifold.maximalAtlas 𝓘(ℝ,BoxFormStokes.Model n) ∞ X :=
    IsManifold.subset_maximalAtlas (show c i ∈ range c from mem_range_self i)
  have U : Domain E c p :=
    ⟨fun i _ hy => (W i.val).smooth_patch hp hy (mem_chart_source E _),
     fun i _ hy => (W i.val).regular hp hy⟩
  have hv : Domain.BoundedVolume k p c (Fintype.card ι) := by
    constructor
    · intro i y hy
      have he : topIn p c (volumeField k p (Fintype.card ι)) i y =
          localVolume k (Fintype.card ι) i.val (W i.val).T (p ((c i).symm y)) :=
        (W i.val).volume_chart hp hy
      rw [he]
      exact (W i.val).bound _ ((W i.val).image hp hy)
    · intro i
      refine ⟨(W i.val).radius,fun y hy => ?_⟩
      have h := (W i.val).small _ ((W i.val).image hp hy)
      rw [← (W i.val).center_patch hp hy,(W i.val).T.symm_apply_apply] at h
      exact h
  have C := U.oriented hs hc (a := volumeField k p (Fintype.card ι))
    (fun i y hy => (hv.bounds i y hy).1)
  obtain ⟨ν,hν,hpos,hvol⟩ := U.exists_volume C b hd hp.continuous hk hv
  exact ⟨↥S,inferInstance,inferInstance,hman,c,C,U,ν,hν,hpos,hvol,hv⟩

theorem oriented_domain (b : E ≃ₗ[ℂ] (ι → ℂ)) (hd : 2 * Fintype.card ι = n+1)
    (hp : Topology.IsOpenEmbedding p) (hk : k.IsKahler)
    {K : Set M} (hK : IsCompact K) (hi : ∀ x, p x ∈ K) :
    ∃ (A : Type) (_ : Fintype A) (_ : ChartedSpace (BoxFormStokes.Model n) X)
      (_ : IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X)
      (c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n))
      (C : OrientedCover c) (U : Domain E c p) (ν : Measure X),
      IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧ U.HasVolume C k ν := by
  obtain ⟨A,hA,cs,hman,c,C,U,ν,hν,hpos,hvol,_⟩ := oriented_domain_bounded b hd hp hk hK hi
  exact ⟨A,hA,cs,hman,c,C,U,ν,hν,hpos,hvol⟩

end DivisorNeighborhoods.Kahler
