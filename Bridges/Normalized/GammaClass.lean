module

public import Bridges.Normalized.FlatSystem
public import ANNSUedaBridge.JetClassesSmooth

/-!
# The class of the curve in Theorem 1.2 (1)

Apply ANNS IV.8.5 to the defining systems on the chosen fiber itself.
The unitary defining equations of the paper may use an arbitrary cover.
A common refinement restores the prescribed first jet.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent Set
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X]
    [IsManifold 𝓘(ℂ,H 2) ∞ X] [T2Space X] {C : Set X}
    {J : Type} {Ω : Set X} {A : System C J Ω}

/-- Exact unitary equations in the paper give a linearization of any
order-one system for this curve, with its prescribed transitions. -/
theorem flatNeighborhood_iff_linearizes (hs : Smooth C) (hc : IsCompact C)
    (ha : A.Order 1) : FlatNeighborhood C ↔ A.Linearizes := by
  constructor
  · rintro ⟨K,a,t,hcov,he⟩
    let V := fun i => (a i).V
    let B : System C K (⋃ i, V i) := {
      ambient_isOpen := isOpen_iUnion fun i => (a i).isOpen
      domain := V
      isOpen := fun i => (a i).isOpen
      subordinate := fun i => subset_iUnion V i
      covers := hcov
      coord := fun i => (a i).f
      holomorphic := fun i => SurfaceModel.hol (a i)
      zero_iff := fun i x hx => ((a i).locus x hx).symm
      generates := fun i => SurfaceModel.generates (a i)
      transition := t.toComplex V
      locally_constant := t.toComplex_locallyConstant V
      unit_norm := fun i j x _ => t.toComplex_unit V i j x
      cocycle := t.toComplex_law V }
    have hb : B.Linear := fun i j x hx => he i j x hx.1 hx.2
    obtain ⟨s,⟨F⟩⟩ := Gauge.exists_change hs hc ha (hb.order 1)
    exact ⟨s,inferInstance,_,F.system,F.left,rfl,F.aligned,F.linear hb⟩
  · rintro ⟨K,_,Ψ,B,_,_,_,hb⟩
    exact MarkedFiber.flat_of_system hs ⟨K,Ψ,B,fun i j x hx => (hb i j x hx).symm⟩

/-- For each order-one presentation, the formal and analytic conditions
of ANNS give exactly the two conditions used in the paper. -/
theorem gamma_iff_of_order_one (hs : Smooth C) (hc : IsCompact C)
    (h : interior C = ∅) (ha : A.Order 1) :
    A.Gamma h ↔ InfiniteType C ∧ ¬ FlatNeighborhood C :=
  (System.gamma_iff h hs hc ha).trans
    (and_congr Iff.rfl (flatNeighborhood_iff_linearizes hs hc ha).symm.not)

/-- The comparison line for an order-one presentation on this surface
is formally trivial and analytically nontrivial near the curve. -/
def ANNSGamma (C : Set X) : Prop :=
  ∃ (h : interior C = ∅) (J : Type) (Ω : Set X) (A : System C J Ω),
    A.Order 1 ∧ A.Gamma h

/-- Infinite type already provides the order-one presentation. -/
theorem annsGamma_iff (hs : Smooth C) (hc : IsCompact C) :
    ANNSGamma C ↔ InfiniteType C ∧ ¬ FlatNeighborhood C := by
  constructor
  · rintro ⟨h,J,Ω,A,ha,hg⟩
    exact (gamma_iff_of_order_one hs hc h ha).mp hg
  · rintro ⟨hi,hf⟩
    obtain ⟨J,Ω,A,ha⟩ := hi 0
    have h := ANNS.ChapterIV.SmoothCurve.empty hs hc
    exact ⟨h,J,Ω,A,ha,(gamma_iff_of_order_one hs hc h ha).mpr ⟨hi,hf⟩⟩

end DivisorNeighborhoods.Gamma
