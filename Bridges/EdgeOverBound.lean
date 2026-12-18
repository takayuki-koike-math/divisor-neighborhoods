module

public import Bridges.EdgeHermitianBounds

/-!
# Curvature and power bounds with only local metrics
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Ueda Kahler Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

open Bundle
open ANNS.HermitianMetric ANNS.ChapterII.Ringed
namespace WeilFrames
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} {n : ℕ} {D : Weil.Divisor A.object}
    (F : WeilFrames A D) (h : A.Pure n) (O : Opens X)


variable (hd : Weil.Effective D) (m : (lineOver A D O).data.Metric)

open ANNS.ManifoldExteriorDerivative Exterior Coefficients
variable (a : Fundamental.Metric (Atlas.open_pure h O))
    (m₀ : (lineOver A D O).data.Metric) {μ : ℕ}

/-- Test the smooth normalized curvature on complex lines near Y. -/
def smallOver (h : A.Pure n) (hd : Weil.Effective D) {O : Opens X}
    (a : Fundamental.Metric (Atlas.open_pure h O))
    (m₀ m : (lineOver A D O).data.Metric) (μ : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝ˢ (Shrink.inside O (supportOf A D)), ∀ v : H n,
    |thetaEntry (realize11 (chernAt (Atlas.open_pure h O) m x)) v| ≤
      B * radiusOver O hd m₀ x ^ (2 * μ) * OneOne.g (a.val x) v v

theorem smallOver_background :
    let g := Atlas.open_pure h O
    letI := g.charted
    letI := g.complex ∞
    ∀ k : Background (H n) O,
      (∀ x v, thetaEntry (k.coeff x x) v = OneOne.g (a.val x) v v) →
      (smallOver h F.effective a m₀ m μ ↔
        ((F.openLineCharts h O).reference m).smallCurvature (F.localCover h O)
          k (Shrink.inside O (supportOf A D))
          (((F.openLineCharts h O).reference m₀).radius (F.localCover h O)
            (F.localEquations h O)) μ) := by
  intro g
  let := g.charted
  let := g.complex ∞
  intro k ht
  unfold smallOver Reference.smallCurvature
  rw [F.radius_local h O m₀]
  apply exists_congr
  intro B
  refine and_congr_right fun _ => eventually_congr (.of_forall fun x => forall_congr' fun v => ?_)
  rw [(F.openLineCharts h O).read_reference m x,ht]

theorem smallOver_reference :
    let g := Atlas.open_pure h O
    letI := g.charted
    letI := g.complex ∞
    ∀ Ω : Kahler.Form (H n) O, Ω.sectionForm = toSection a.form →
      (smallOver h F.effective a m₀ m μ ↔
        ((F.openLineCharts h O).reference m).smallCurvature (F.localCover h O)
          Ω.toBackground (Shrink.inside O (supportOf A D))
          (((F.openLineCharts h O).reference m₀).radius (F.localCover h O)
            (F.localEquations h O)) μ) := by
  intro g
  let := g.charted
  let := g.complex ∞
  intro Ω he
  have ht (x : O) (v : H n) :
      thetaEntry (Ω.toBackground.coeff x x) v = OneOne.g (a.val x) v v := by
    have hx := (g.coord x).map_source (g.mem x)
    change thetaEntry (coordinate (g.coord x) Ω.sectionForm (g.coord x x)) v = _
    rw [he,coordinate_section a (g.admitted x) hx,
      fundamental_length (a.in_frame (g.admitted x) hx).isHermitian,g.matrix_self]
  exact F.smallOver_background h O m a m₀ Ω.toBackground ht

theorem smallOver_iff (hY : IsCompact (supportOf A D)) (hO : supportOf A D ⊆ O) :
    smallOver h hd a m₀ m μ ↔ estimates a (Shrink.inside O (supportOf A D))
      (weightOver O hd m) (radiusOver O hd m₀) μ := by
  let g := Atlas.open_pure h O
  let := g.charted
  let := g.complex ∞
  let E := choose A hd
  have hb := Reference.estimates_iff_curvature (μ := μ) (E.localCover h O)
    (hermitianBackground a) (E.localEquations h O) ((E.openLineCharts h O).reference m₀)
    ((E.openLineCharts h O).reference m) (Shrink.compact hO hY)
  rw [estimates_hermitian a (fun _ hx => smooth_over h O hd m hx)]
  refine (E.smallOver_background h O m a m₀ (hermitianBackground a)
    (hermitian_diagonal a)).trans (hb.symm.trans ?_)
  rw [E.weight_local h O m,E.radius_local h O m₀]

variable {u : X → ℝ} {β : ℝ}

include h in
theorem power_over (hY : IsCompact (supportOf A D)) (hO : supportOf A D ⊆ O) :
    WeilPower A D u β ↔ ∃ B : ℝ, 0 < B ∧
      ∀ᶠ x in punctured (Shrink.inside O (supportOf A D)),
        u x.val ≤ B * radiusOver O hd m x ^ (-β) := by
  let := (Atlas.open_pure h O).charted
  let := (Atlas.open_pure h O).complex ∞
  let G := choose A hd
  obtain ⟨r⟩ := (line A D).data.metric_exists_countable
  have hc := VersionSeven.canonical_power (u := u) (β := β) h hd hY r
  rw [← Shrink.map_punctured hO] at hc
  simp only [eventually_map] at hc
  refine hc.trans ?_
  have hr := G.radius_restrict h O r
  have he : (fun x : O => sectionRadius hd r x.val) = radiusOver O hd (G.restrictMetric h O r) :=
    hr.symm
  change (∃ B : ℝ, 0 < B ∧ ∀ᶠ x in punctured (Shrink.inside O (supportOf A D)),
    u x.val ≤ B * (fun x : O => sectionRadius hd r x.val) x ^ (-β)) ↔ _
  rw [he,show radiusOver O hd (G.restrictMetric h O r) = _ from
    G.radius_local h O (G.restrictMetric h O r),show radiusOver O hd m = _ from G.radius_local h O m]
  exact Reference.power_independent (u := u ∘ Subtype.val) (G.localCover h O) _ _ _
    (Shrink.compact hO hY)

end WeilFrames
end DivisorNeighborhoods.Lecture
