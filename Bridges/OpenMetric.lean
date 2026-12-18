module

public import Bridges.OpenLength
public import Bridges.OpenBundle

/-!
# Lemma 4.1 with a background metric only near the support

Glue on the original manifold from the original extension. The unit ball
used to test the curvature and logarithmic derivative is the one on the
open submanifold. The auxiliary extension of the length is never
differentiated.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Shrink
open Filter Set Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Gluing Assembly Ueda
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {Y U : Set M} {O : TopologicalSpace.Opens M}
    {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) {m μ : ℕ}
    {R : Type} {V : R → Set M} {C : Flat.LineCocycle (E := E) V}

theorem local_scale (hO : Y ⊆ O) (k : Background E O)
    (D : Equations Y L) (H : Reference L)
    {A : Jet.DivisorData (E := E) Y m}
    (P : Presentation A C (H.metric cover) (D.sectionD cover))
    (hY : IsCompact Y) (hc : Y ⊆ ⋃ i, V i) (τ : Flat.CenterGenerator Y C) (hμ : 0 < μ)
    (jet : Extension τ (Ideals.orderFor m μ)) :
    ∃ (r : M → ℝ) (_ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ r) (_ : ∀ x, 0 < r x)
      (c B : ℝ), 0 < c ∧ 0 < B ∧ ∀ᶠ x in punctured Y,
        let ψ := fun z => -Real.log (r z * H.radius cover D z ^ 2)
        c * H.radius cover D x ^ 2 ≤ Real.exp (-ψ x) ∧
        Real.exp (-ψ x) ≤ B * H.radius cover D x ^ 2 ∧
        ∃ y : O, x ∈ (chartAt E y.val).source ∧
          (∀ v : E, (length (k.length y)).size x v ≤ 1 →
            ‖fderiv ℝ (localFn E ψ y.val) (chartAt E y.val x) v‖ ^ 2 ≤
              B * (H.radius cover D x ^ 2)⁻¹) ∧
          (∀ v : Fin 2 → E, (∀ i, (length (k.length y)).size x (v i) ≤ 1) →
            ‖Connection.ddc (localFn E ψ y.val) (chartAt E y.val x) v‖ ≤
              B * H.radius cover D x ^ (2 * μ)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hz := D.zero_set cover
  unfold Reference.radius
  generalize D.sectionD cover = σ at P hz ⊢
  subst Y
  obtain ⟨K,hK,hi,_⟩ := exists_compact_between hY O.isOpen hO
  let X := ↥(interior K \ {y | σ y = 0})
  let p : X → M := Subtype.val
  have hr : Region σ p K := Region.shrink hK hi
  let center : {y | σ y = 0} → O := fun y => ⟨y.val,hO y.property⟩
  obtain ⟨g,r,hs,hp,he,_,_,_,_,c,B,hc',hB,hb⟩ :=
    Gluing.lemma_4_1 P τ hY hc hK hr.inside hr.nonzero
      (fun y => length (k.length (center y))) hμ jet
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
  exact ⟨hl,hu,center y,hy,hg,ht⟩

/-- The metric stays on [D] over the original ambient manifold. -/
theorem metric (hO : Y ⊆ O) (k : Background E O)
    (D : Equations Y L) (H : Reference L) (hY : IsCompact Y)
    {A : Jet.DivisorData (E := E) Y m}
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj})
    (B : EqualNormRefinement L C) (hc : Y ⊆ ⋃ i, V i)
    (τ : Flat.CenterGenerator Y C) (hμ : 0 < μ) (jet : Extension τ (Ideals.orderFor m μ)) :
    ∃ Hμ : Reference L, Estimates45 k (inside O Y)
      (Hμ.weight cover D ∘ Subtype.val) (H.radius cover D ∘ Subtype.val) μ := by
  obtain ⟨r,hs,hp,c,Q,hc',hQ,hb⟩ :=
    local_scale cover hO k D H (B.presentation cover D H hA) hY hc τ hμ jet
  let Hμ := H.rescale r hs hp
  refine ⟨Hμ,c,Q,hc',hQ,?_⟩
  have he : (fun z => -Real.log (r z * H.radius cover D z ^ 2)) = Hμ.weight cover D := by
    funext z
    rw [← H.rescale_radius cover D r hs hp z]
    rfl
  rw [← map_punctured hO,eventually_map] at hb
  filter_upwards [hb,eventually_punctured isOpen_univ (subset_univ (inside O Y))] with x hx hn
  rw [he] at hx
  obtain ⟨hl,hu,y,hy,hg,ht⟩ := hx
  have hf : SmoothAt E (Hμ.weight cover D ∘ Subtype.val) x := by
    rw [← weight O cover D Hμ]
    exact (reference O Hμ).weight_smooth (covers O cover) (equations O D) hn.2
  refine ⟨hl,hu,(operatorBounds_iff k hf (y := y) ⟨trivial,hy⟩ _ _).mpr ?_⟩
  exact operator k _ hy _ _ hg ht

end DivisorNeighborhoods.Shrink
