module

public import Bridges.Normalized.StripMarking

/-!
# Theorem 1.2 with the marked gluing of §3

The finite type at a root of unity, the normalized potential used at
that type, and the implication from class gamma to non-linearizability
are proved on the actual fibers. The final PSH implication of
Koike–Ogawa 1.5 remains explicit.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    [T2Space X] [SigmaCompactSpace X]
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- Use the comparison only at roots of unity in the proof of Lemma 3.1. -/
theorem lemma_3_1_of_marked_fibers [∀ z, T2Space (F z)]
    (D : ClosedTubes F K) (W : ∀ z, Atlas (F z)) (k : ∀ z, (W z).Pure 2)
    (hr : ∀ z, SquareRetraction (W z) (D.curve z)) :
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    letI : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
    let G := goodSet D.radius (fun _ => StrongBoundary)
    JointTransport D →
    (∀ z, RootParameter z → MarkedFiber.Matches (D.curve z) z) →
    ∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j := by
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  intro G hm h
  exact lemma_3_1_with_ueda D W k hr hm (fun z _ _ _ hz _ => ((h z hz).finite hz).exists)

/-- The fixed-parameter ANNS theorem is applied after identifying the
fiber by its period labels. No assertion about the existence of the
parameterized threefold is made here. -/
theorem theorem_1_2_of_marking (D : SuspensionCharts X S) (P : PeriodMarking D)
    (M : TubeMap T (range D.zero)) (U : Set X) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)}) :
    ∃ W : ∀ z, Atlas (F z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular D.atlas (M.total z)) ∧
    (∀ z, Immersive (k z) D.pure (M.total z)) ∧
    (∀ z, SquareRetraction (W z) (T.curve z)) ∧
    letI := D.pure.charted
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    letI : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
    let flat := fun z => FlatNeighborhood (T.curve z)
    let pshOn := fun z => pshRestriction (k z)
    let gamma := fun z => InfiniteType (T.curve z) ∧ ¬ flat z
    (∀ z, MarkedFiber.Matches (T.curve z) z) ∧
    (∀ z, RootParameter z → ∃! m, FiniteType (T.curve z) m) ∧
    (∀ z, ¬ RootParameter z → InfiniteType (T.curve z)) ∧
    (∀ z, gamma z → ¬ Linearizable z) ∧
    ((∀ z, ¬ RootParameter z → ¬ Linearizable z →
      ∀ V : Set (F z), IsOpen V → T.curve z ⊆ V →
      ∀ Φ : F z → WithTop ℝ, ContinuousOn Φ V → pshOn z (V \ T.curve z) Φ →
      ∀ y ∈ T.curve z, Φ y ≠ ⊤) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      gamma z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)}) := by
  obtain ⟨W,k,hw,hi,hret,h⟩ := theorem_1_2_with_ueda D M U ho he
  refine ⟨W,k,hw,hi,hret,?_⟩
  let := D.pure.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  let : T2Space K := M.embedding.t2Space
  let : ∀ t, T2Space (F t) := fun t => (T.embedding t).t2Space
  intro flat pshOn gamma
  obtain ⟨_,_,_,hinf,hd⟩ := h
  have hmatch (z : Circle) : MarkedFiber.Matches (T.curve z) z :=
    P.identify_fiber M ho (he z) (hw z) (hi z)
  have hlin (z : Circle) (hz : gamma z) : ¬ Linearizable z :=
    (hmatch z).not_linearizable ((hret z).smooth (k z)) hz.2
  refine ⟨hmatch,fun z => (hmatch z).finite,?_,hlin,?_⟩
  · intro z hz
    exact (hinf z).mpr (D.infinite_type M ho (he z) (hw z) (hi z)
      (mt (torsionNormal_iff z).mp hz))
  exact hd (fun z _ _ _ hz _ => ((hmatch z).finite hz).exists) (fun z _ => hlin z)

end DivisorNeighborhoods.Gamma
