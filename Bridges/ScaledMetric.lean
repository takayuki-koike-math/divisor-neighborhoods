module

public import Bridges.CenteredBounds
public import Bridges.Presentation
public import Bridges.JetOrder

/-!
# Lemma 4.1 in the original holomorphic frames

Return a metric on the divisor bundle as a positive smooth rescaling
of the original coefficients. State all three inequalities in (4.5)
on the ambient punctured filter, with a single pair of constants.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda Kahler Gluing
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y U : Set M} {x : M} {m μ : ℕ}
    {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (cover : ∀ x : M, ∃ i, x ∈ W i)

namespace Reference

def rescale (H : Reference L) (r : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r)
    (hp : ∀ x, 0 < r x) : Reference L where
  r i x := r x * H.r i x
  pos i x hx := mul_pos (hp x) (H.pos i x hx)
  smooth i := hs.contMDiffOn.mul (H.smooth i)
  change i j x hx := by rw [H.change i j x hx,mul_assoc]

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsScalarTower ℝ ℂ E] in
theorem rescale_radius (H : Reference L) (D : Equations Y L)
    (r : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r) (hp : ∀ x, 0 < r x) (x : M) :
    (H.rescale r hs hp).radius cover D x ^ 2 = r x * H.radius cover D x ^ 2 := by
  obtain ⟨j,hj⟩ := cover x
  rw [radius_sq cover _ _ hj,radius_sq cover _ _ hj,← mul_assoc]
  rfl

def weight (H : Reference L) (D : Equations Y L) (x : M) : ℝ :=
  -Real.log (H.radius cover D x ^ 2)

theorem weight_smooth (H : Reference L) (D : Equations Y L) (hx : x ∉ Y) :
    SmoothAt E (H.weight cover D) x := H.smooth_potential cover D hx

end Reference

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M]
    {R : Type} {V : R → Set M} {C : Flat.LineCocycle (E := E) V}

/-- Equation (4.5) for a weight ψ and the reference radius r. -/
def Kahler.Estimates45 (k : Background E M) (Y : Set M) (ψ r : M → ℝ) (μ : ℕ) : Prop :=
  ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ x in punctured Y,
    c * r x ^ 2 ≤ Real.exp (-ψ x) ∧ Real.exp (-ψ x) ≤ B * r x ^ 2 ∧
    operatorBounds k ψ x x (B * (r x ^ 2)⁻¹) (B * r x ^ (2 * μ))

omit [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] in
theorem Kahler.Estimates45.bounds {k : Background E M} {ψ r : M → ℝ}
    (h : Estimates45 k Y ψ r μ) : derivativeBounds k Y ψ r μ := by
  obtain ⟨_,B,_,hB,h⟩ := h
  exact ⟨B,hB,h.mono fun _ hx => hx.2.2⟩

namespace Equations

open ANNS.HermitianMetric

/-- The output of the jet construction, before changing back from the
local charts centered on the support. -/
theorem scale_of_extension (k : Background E M) (D : Equations Y L) (H : Reference L)
    {A : Jet.DivisorData (E := E) Y m}
    (P : Presentation A C (H.metric cover) (D.sectionD cover))
    (hY : IsCompact Y) (hc : Y ⊆ ⋃ i, V i)
    (τ : Flat.CenterGenerator Y C) (hμ : 0 < μ)
    (jet : Assembly.Extension τ (Ideals.orderFor m μ)) :
    ∃ (r : M → ℝ) (_ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r) (_ : ∀ x, 0 < r x)
      (c B : ℝ), 0 < c ∧ 0 < B ∧ ∀ᶠ x in punctured Y,
        let ψ := fun z => -Real.log (r z * H.radius cover D z ^ 2)
        c * H.radius cover D x ^ 2 ≤ Real.exp (-ψ x) ∧
        Real.exp (-ψ x) ≤ B * H.radius cover D x ^ 2 ∧
        ∃ y : M, x ∈ (chartAt E y).source ∧
        operatorBounds k ψ y x (B * (H.radius cover D x ^ 2)⁻¹)
          (B * H.radius cover D x ^ (2 * μ)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hz := D.zero_set cover
  unfold Reference.radius
  generalize D.sectionD cover = σ at P hz ⊢
  subst Y
  obtain ⟨K,hK,hi,_⟩ := exists_compact_between hY isOpen_univ (subset_univ _)
  let X := ↥(interior K \ {y | σ y = 0})
  let p : X → M := Subtype.val
  have hr : Region σ p K := Region.shrink hK hi
  obtain ⟨g,r,hs,hp,he,_,_,_,_,c,B,hc',hB,hb⟩ :=
    Gluing.lemma_4_1 P τ hY hc hK hr.inside hr.nonzero (fun y => k.length y) hμ jet
  refine ⟨r,hs,hp,c,B,hc',hB,?_⟩
  have he' : (fun z => -Real.log (r z * (H.metric cover).metricNorm z (σ z) ^ 2)) =
      potential g σ := by
    funext z
    rw [← he z]
    rfl
  rw [← hr.map_nearZeros,eventually_map]
  filter_upwards [hb] with x hx
  obtain ⟨y,_,hy,hl,hu,hg,ht⟩ := hx
  rw [he']
  exact ⟨hl,hu,y,hy,hg,ht⟩

/-- Lemma 4.1 with a specified multiplicity bound and a single finite jet.
The hypotheses identify the divisor ideal in every frame. -/
theorem metric_of_data (D : Equations Y L) (hY : IsCompact Y)
    {A : Jet.DivisorData (E := E) Y m}
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj}) :
    ∀ (k : Background E M) (H : Reference L) {μ : ℕ}, 0 < μ →
      ∀ {R : Type} {V : R → Set M} {C : Flat.LineCocycle (E := E) V},
      EqualNormRefinement L C → Y ⊆ ⋃ i, V i →
      ∀ τ : Flat.CenterGenerator Y C, Assembly.Extension τ (Ideals.orderFor m μ) →
      ∃ Hμ : Reference L,
        Estimates45 k Y (Hμ.weight cover D) (H.radius cover D) μ := by
  intro k H μ hμ R V C B hc τ jet
  obtain ⟨r,hs,hp,c,Q,hc',hQ,hb⟩ :=
    D.scale_of_extension cover k H (B.presentation cover D H hA) hY hc τ hμ jet
  let Hμ := H.rescale r hs hp
  refine ⟨Hμ,c,Q,hc',hQ,?_⟩
  have he : (fun z => -Real.log (r z * H.radius cover D z ^ 2)) = Hμ.weight cover D := by
    funext z
    rw [← H.rescale_radius cover D r hs hp z]
    rfl
  filter_upwards [hb,eventually_punctured isOpen_univ (subset_univ Y)] with x hx hn
  rw [he] at hx
  obtain ⟨hl,hu,y,hy,hb⟩ := hx
  exact ⟨hl,hu,(operatorBounds_iff k (Hμ.weight_smooth cover D hn.2) hy _ _).mpr hb⟩

/-- The order works for every comparison with the same transition norms. -/
theorem uniform_metric (D : Equations Y L) (hY : IsCompact Y) :
    ∃ m : ℕ, 0 < m ∧
      ∀ (k : Background E M) (H : Reference L) {μ : ℕ}, 0 < μ →
        ∀ {R : Type} {V : R → Set M} {C : Flat.LineCocycle (E := E) V},
        EqualNormRefinement L C → Y ⊆ ⋃ i, V i →
        ∀ τ : Flat.CenterGenerator Y C, Assembly.Extension τ (Ideals.orderFor m μ) →
        ∃ Hμ : Reference L,
          Estimates45 k Y (Hμ.weight cover D) (H.radius cover D) μ := by
  obtain ⟨m,A,hA⟩ := D.divisor_data hY (fun x _ => mem_iUnion.mpr (cover x))
  exact ⟨m,A.positive,D.metric_of_data cover hY hA⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem small_of_bounds (k : Background E M) (D : Equations Y L) (H Hμ : Reference L)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hs : derivativeBounds k Y (Hμ.weight cover D) (H.radius cover D) μ) :
    SmallMetric k (Hμ.metric cover) (H.metric cover) (D.sectionD cover)
      (Subtype.val : ↥(U \ Y) → M) μ := by
  let p := (Subtype.val : ↥(U \ Y) → M)
  have r : Region (D.sectionD cover) p (closure U) := by
    refine ⟨Topology.IsEmbedding.subtypeVal,?_,?_,hK,fun x => subset_closure x.property.1⟩
    · intro x h
      exact x.property.2 (by change p x ∈ Y; rw [D.zero_set cover]; exact h)
    · rw [← D.zero_set cover,show range p = U \ Y from Subtype.range_val,
        union_sdiff_self,union_eq_self_of_subset_left hy]
      exact hU
  apply (centered_iff k r (fun x => Hμ.weight_smooth cover D x.property.2)).mpr
  rw [← D.zero_set cover]
  exact hs

end Equations

namespace VersionSeven

variable {I : Type} {Z : I → Set M}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → M) ⁻¹' Z i)}

/-- Lemma 4.1 with the same type of metric for the input and the output. -/
theorem lemma_4_1 (Ω : Kahler.Form E M) (D : Equations Y L) (H : Reference L)
    (hY : IsCompact Y) (a : Ueda.Flat.NeighborhoodCocycleExtension Y Z t R)
    (j : R → J) (hj : ∀ i, a.domain i ⊆ W (j i))
    (τ : Flat.CenterGenerator Y (Flat.comparison L a j hj)) (hi : Assembly.InfiniteType τ)
    (hμ : 0 < μ) : ∃ Hμ : Reference L,
    Estimates45 Ω.toBackground Y (Hμ.weight cover D) (H.radius cover D) μ := by
  obtain ⟨m,_,hm⟩ := D.uniform_metric cover hY
  obtain ⟨e⟩ := hi (Ideals.orderFor m μ)
  exact hm Ω.toBackground H hμ (EqualNormRefinement.comparison L a j hj) a.covers τ e

end VersionSeven
end DivisorNeighborhoods
