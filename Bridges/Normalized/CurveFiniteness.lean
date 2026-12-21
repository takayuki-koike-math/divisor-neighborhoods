module

public import Bridges.Normalized.StripPull
public import Bridges.Normalized.StripBounds
public import Bridges.Normalized.HedgehogOrbit
public import Bridges.Normalized.LeafCylinder
public import Bridges.Normalized.Propagate

/-!
# Finiteness on the elliptic curve in Theorem 1.2(3)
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


attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- Koike–Ogawa §5, first step, in the transversal over the origin.
The return radius and both boundary bounds precede the choice of the
intermediate orbit point. -/
theorem finite_origin {z : Circle} (T : StripTest z) (h : HedgehogInput z) :
    T.g (0,0) ≠ ⊤ := by
  obtain ⟨ε,hε,hu⟩ := T.radius
  obtain ⟨δ,hδ,hs⟩ := finite_excursion h hε
  obtain ⟨M,hM⟩ := T.end_bound hδ hu
  have hzero : (0 : ℂ).im ∈ Icc (0 : ℝ) 1 := by simp
  have hU := hu 0 hzero 0 (by simpa using hε.le)
  intro ht
  have hc : ContinuousAt (fun w : ℂ => T.g (0,w)) 0 :=
    (T.cont.continuousAt (T.op.mem_nhds hU)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hgt : (M : WithTop ℝ) < T.g (0,0) := by rw [ht]; exact WithTop.coe_lt_top _
  obtain ⟨η,hη,hsmall⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (lt_mem_nhds hgt))
  obtain ⟨w,m,n,hm,hw,hl,ha,hb,hi⟩ := hs η hη
  have mem (j : ℕ) (hj : j ≤ n) (a : ℂ) (h' : a.im ∈ Icc (0 : ℝ) 1) :
      (a,w j) ∈ T.U := hu _ h' _ (hw j hj).2.le
  have hbnd := leaf_bound T hm hl (fun j hj => (hw j hj).1) mem
    (hM _ ha (hw 0 (Nat.zero_le n)).2.le) (hM _ hb (hw n le_rfl).2.le)
  have hg : (M : WithTop ℝ) < T.g (0,w m) :=
    hsmall (show w m ∈ Metric.ball 0 η by simpa using hi)
  rw [T.agrees _ (mem _ hm.le _ hzero) (hw m hm.le).1,WithTop.coe_lt_coe] at hg
  exact hg.not_ge hbnd

/-- The implication from Koike–Ogawa Theorem 1.5 used by v7. The
hypotheses on the function are exactly those of the previous example. -/
theorem koike_ogawa_finite {X : Type} [TopologicalSpace X] {A : Atlas X} (k : A.Pure 2)
    {z : Circle} {C : Set X} (h : HedgehogInput z) :
    letI := k.charted
    MarkedFiber.Matches C z →
    ∀ V : Set X, IsOpen V → C ⊆ V →
    ∀ Φ : X → WithTop ℝ, ContinuousOn Φ V → pshRestriction k (V \ C) Φ →
    ∀ x ∈ C, Φ x ≠ ⊤ := by
  let := k.charted
  intro he V ho hv Φ hc hp
  obtain ⟨T,hT⟩ := strip_test k ho hv hc hp he
  have hf := finite_strip T (finite_origin T h)
  intro x hx
  obtain ⟨a,ha,ha'⟩ := hT x hx
  rw [← ha']
  exact hf a ha

end DivisorNeighborhoods.Gamma.Family.Tubes
