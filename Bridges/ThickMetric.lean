module

public import Bridges.PrimitiveV7Support

/-!
# From adapted frames to a metric with the estimates of Lemma 4.1

This version works directly at the order of the divisor ideal. The
geometric argument only uses the discrepancy of the lifted units.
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

omit [SigmaCompactSpace M] [T2Space M] in
theorem scale_of_adapted (hO : Y ⊆ O) (k : Background E O)
    (D : Equations Y L) (H : Reference L)
    {A : Jet.DivisorData (E := E) Y m}
    (P : Presentation A C (H.metric cover) (D.sectionD cover))
    (hY : IsCompact Y) (a : Adapted C A (2 * μ + 1)) (ρ : Partition a) :
    let r := fun z => Real.exp (P.correction a ρ z)
    ∃ (c B : ℝ), 0 < c ∧ 0 < B ∧ ∀ᶠ x in punctured Y,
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
  let g := P.metric a ρ
  intro r
  have he (z : M) : g.metricNorm z (σ z) ^ 2 =
      r z * (H.metric cover).metricNorm z (σ z) ^ 2 := P.metric_sq a ρ z (σ z)
  obtain ⟨_,c,B,hc',hB,hb⟩ := P.reference_bounds_unit a ρ hY hK hr.inside hr.nonzero
    (fun y => length (k.length (center y)))
  refine ⟨c,B,hc',hB,?_⟩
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
theorem metric_of_adapted (hO : Y ⊆ O) (k : Background E O)
    (D : Equations Y L) (H : Reference L) (hY : IsCompact Y)
    {A : Jet.DivisorData (E := E) Y m}
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj})
    (B : EqualNormRefinement L C) (a : Adapted C A (2 * μ + 1)) :
    ∃ Hμ : Reference L, Estimates45 k (inside O Y)
      (Hμ.weight cover D ∘ Subtype.val) (H.radius cover D ∘ Subtype.val) μ ∧
    Primitive.WithOrder Y (O : Set M) W D.w (2*μ+1) (Hμ.curvatureForm cover) ∧
    (∃ K : Set M, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, ∀ i, Hμ.r i x = H.r i x) := by
  obtain ⟨ρ,hρ⟩ := Partition.exists_inside a hY O.isOpen hO
  let P := B.presentation cover D H hA
  let r := fun z => Real.exp (P.correction a ρ z)
  have hs := P.factor_smooth a ρ
  have hp : ∀ z, 0 < r z := fun _ => Real.exp_pos _
  obtain ⟨c,Q,hc',hQ,hb⟩ := scale_of_adapted cover hO k D H P hY a ρ
  let Hμ := B.corrected cover D H hA a ρ
  refine ⟨Hμ,⟨c,Q,hc',hQ,?_⟩,B.corrected_primitive cover D H hA a ρ (by omega) hY O.isOpen hO,
    B.corrected_outside cover D H hA a ρ hρ⟩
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
