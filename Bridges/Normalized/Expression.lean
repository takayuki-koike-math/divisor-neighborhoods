module

public import Bridges.Normalized.Levi
public import ANNSUeda.Boxes

/-!
# The local expression of the potential in v7, Lemma 3.1

Keep the defining equation and the smooth factor supplied by ANNS V.4.6.
The product chart is chosen with this very equation as second coordinate,
so no change of unit can affect the value of the factor on the curve.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent Filter Set
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] {C U : Set X} {Φ : X → ℝ} {ℓ : ℕ}

/-- The two conventions for the exponent in lines 912–919. -/
theorem normalized_power (z : ℂ) (m : ℕ) :
    ‖z‖ ^ (-(2 * (m : ℝ))) = (‖z‖ ^ (2 * m))⁻¹ := by
  rw [Real.rpow_neg (norm_nonneg _),show 2 * (m : ℝ) = ↑(2 * m : ℕ) by norm_cast,
    Real.rpow_natCast]

/-- At every point, use the generator condition in the definition of
ANNS Equation and the regularity of the curve to obtain a product chart.
This statement retains the given potential and integer exponent. -/
theorem expression_at_of_normalized
    (hs : ANNS.ChapterIV.SmoothCurve.Smooth C) (hc : IsClosed C)
    (ho : IsOpen U) (hu : C ⊆ U) (hΦ : ANNS.ChapterV.Strong (U \ C) Φ)
    (hn : ANNS.ChapterV.NormalizedAt C ℓ Φ) (p : C) :
    ∃ (c : OpenPartialHomeomorph X (ℂ × ℂ)) (b : X → ℝ),
      ∀ᶠ y in 𝓝 p.val, UedaExpressionAt C Φ ℓ c b y ∧ 0 < b y := by
  obtain ⟨D,b,hb⟩ := hn p
  obtain ⟨v⟩ := Ueda.Background.regularCurveGeneratorDerivative_of_analytic
    Ueda.Background.planeHolomorphicAnalytic_proved C D.domain D.isOpen D.func
      D.holomorphic p.val ⟨p.property,D.point_mem⟩ (hs p.val p.property)
      (D.generates p.val ⟨p.property,D.point_mem⟩)
  obtain ⟨P,hp,_,he⟩ := v.exists_productChart C (fun _ => D.zero_iff) p.property
  refine ⟨P.chart,b,?_⟩
  filter_upwards [hb,P.domain_open.mem_nhds hp.2,ho.mem_nhds (hu p.property)] with y hy hd hyU
  obtain ⟨hby,hpos,hone,hoff⟩ := hy
  have hf := P.forward_holomorphic.contMDiffAt (P.domain_open.mem_nhds hd)
  have hi := P.inverse_holomorphic.contMDiffAt
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (show P.chart y ∈ P.box from hd.2))
  refine ⟨⟨hd.1,hf.comp y (SurfaceModel.toPair y),?_,P.zero_iff y hd,
    hby.comp y (SurfaceModel.toPairReal y),hone,?_⟩,hpos⟩
  · exact (SurfaceModel.ofPair (P.chart.symm (P.chart y))).comp (P.chart y) hi
  · intro hnC
    refine ⟨?_,SurfaceModel.levi_pos (ho.sdiff hc) hΦ ⟨hyU,hnC⟩⟩
    have hcoord : (P.chart y).2 = D.func y := he hd
    rw [hoff hnC,hcoord,normalized_power]

/-- The analytic output still needed from Ueda's finite type construction.
The same potential must satisfy both ANNS conditions. -/
def NormalizedPotential (C : Set X) : Prop :=
  ∃ (ℓ : ℕ) (U : Set X) (Φ : X → ℝ), 0 < ℓ ∧ IsOpen U ∧ C ⊆ U ∧
    ANNS.ChapterV.Strong (U \ C) Φ ∧ ANNS.ChapterV.NormalizedAt C ℓ Φ

theorem NormalizedPotential.expressions (h : NormalizedPotential C)
    (hs : ANNS.ChapterIV.SmoothCurve.Smooth C) (hc : IsClosed C) : UedaExpressions C := by
  obtain ⟨ℓ,U,Φ,hℓ,ho,hu,hΦ,hn⟩ := h
  refine ⟨Φ,ℓ,hℓ,?_⟩
  intro x hx
  obtain ⟨c,b,hcb⟩ := expression_at_of_normalized hs hc ho hu hΦ hn ⟨x,hx⟩
  exact ⟨c,b,hcb.mono fun _ hy => hy.1⟩

end DivisorNeighborhoods.Gamma
