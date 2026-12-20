module

public import Bridges.Normalized.GammaExample

/-!
# The disc tests used on the square suspension in Koike–Ogawa §5
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600


/-- Pullback to the ANNS strip. Only the domain and the extended function
are needed at the zero section. The real representative is tested off it. -/
structure StripTest (z : Circle) where
  U : Set (ℂ × ℂ)
  g : ℂ × ℂ → WithTop ℝ
  f : ℂ × ℂ → ℝ
  op : IsOpen U
  sub : U ⊆ (MarkedFiber.model z).window
  mid : ∀ a ∈ (MarkedFiber.model z).strip, (a,0) ∈ U
  sat : ∀ {p q}, p ∈ U → q ∈ (MarkedFiber.model z).window →
    (MarkedFiber.model z).Related p q → q ∈ U ∧ g p = g q ∧ f p = f q
  cont : ContinuousOn g U
  agrees : ∀ p ∈ U, p.2 ≠ 0 → g p = ↑(f p)
  disc : ∀ {D : Set ℂ}, IsOpen D → ∀ γ : ℂ → ℂ × ℂ, AnalyticOnNhd ℂ γ D →
    (∀ t ∈ D, γ t ∈ U ∧ (γ t).2 ≠ 0) →
    ANNS.OneVariable.SubharmonicOn (Disc.finite (f ∘ γ)) D

end DivisorNeighborhoods.Gamma.Family.Tubes
