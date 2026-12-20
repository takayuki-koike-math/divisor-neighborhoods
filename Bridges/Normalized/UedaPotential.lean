module

public import Bridges.Normalized.FlatSystem
public import ANNSUedaBridge.Theorem46

/-!
# The normalized function of Lemma 3.1 from ANNS V.4.6

This step uses only the finite type of the curve in the actual fiber.
It is independent of any presentation by a fixed suspension model.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- Apply V.4.6 on the surface charted by the given pure atlas. -/
theorem normalized_of_finite {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Atlas X} {C : Set X} (k : A.Pure 2) (h : SquareRetraction A C) :
    letI := k.charted
    letI := k.complex ∞
    ∀ m, FiniteType C m → ∃ (V : Set X) (Φ : X → ℝ),
      IsOpen V ∧ C ⊆ V ∧ ANNS.ChapterV.Strong (V \ C) Φ ∧
        ANNS.ChapterV.NormalizedAt C m Φ := by
  let := k.charted
  let := k.complex ∞
  exact fun _ hm => ANNS.ChapterV.theorem_4_6_normalized (h.smooth k) h.compact
    (MarkedFiber.connected h) hm

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    [T2Space X] [SigmaCompactSpace X]
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- No separate smooth potential or normal tube is required. -/
theorem lemma_3_1_with_ueda [∀ z, T2Space (F z)]
    (D : ClosedTubes F K) (W : ∀ z, Atlas (F z)) (k : ∀ z, (W z).Pure 2)
    (hr : ∀ z, SquareRetraction (W z) (D.curve z)) :
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    letI : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
    let finiteType := fun z => ∃ m, FiniteType (D.curve z) m
    let G := goodSet D.radius (fun _ => StrongBoundary)
    JointTransport D →
    (∀ z, SquareRetraction (W z) (D.curve z) → holonomy z 0 = 0 →
      HasDerivAt (holonomy z) (z : ℂ) 0 → RootParameter z →
      (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) → finiteType z) →
    ∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j := by
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  intro finiteType G hm hf
  exact lemma_3_1_with_tube D W k hr hm hf
    (fun z => normalized_of_finite (k z) (hr z))

/-- Theorem 1.2 with the finite type criterion and dynamical implications
kept separate from Ueda's construction. -/
theorem theorem_1_2_with_ueda (D : SuspensionCharts X S)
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
    let finiteType := fun z => ∃ m, FiniteType (T.curve z) m
    let gamma := fun z => InfiniteType (T.curve z) ∧ ¬ flat z
    (∀ z, HasOrder (T.curve z) 1) ∧
    (∀ z, LocalLineTube (T.curve z)) ∧
    (∀ z m, FiniteType (T.curve z) m ↔ VersionSeven.intrinsicType (k z) (T.curve z) = ↑m) ∧
    (∀ z, InfiniteType (T.curve z) ↔ VersionSeven.intrinsicType (k z) (T.curve z) = ⊤) ∧
    ((∀ z, SquareRetraction (W z) (T.curve z) → holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z) →
    (∀ z, SquareRetraction (W z) (T.curve z) → gamma z → ¬ Linearizable z) →
    (∀ z, ¬ RootParameter z → ¬ Linearizable z →
      ∀ V : Set (F z), IsOpen V → T.curve z ⊆ V →
      ∀ Φ : F z → WithTop ℝ, ContinuousOn Φ V → pshOn z (V \ T.curve z) Φ →
      ∀ y ∈ T.curve z, Φ y ≠ ⊤) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      gamma z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)}) := by
  obtain ⟨W,k,hw,hi,hret,h⟩ := theorem_1_2_with_tube D M U ho he
  refine ⟨W,k,hw,hi,hret,?_⟩
  let := D.pure.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  let : T2Space K := M.embedding.t2Space
  intro flat pshOn finiteType gamma
  obtain ⟨h₁,ht,hf,hinf,hd⟩ := h
  let : ∀ z, T2Space (F z) := fun z => (T.embedding z).t2Space
  exact ⟨h₁,ht,hf,hinf,fun hko => hd hko
    (fun z => normalized_of_finite (k z) (hret z))⟩

end DivisorNeighborhoods.Gamma
