module

public import Bridges.Normalized.TubeChart

/-!
# Lemma 3.1 and Theorem 1.2 with the tubular coordinates constructed

In Lemma 3.1 we only need the tube in finite type. In the actual
suspension every fiber has a first-order system.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    [T2Space X] [SigmaCompactSpace X]
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- Construct the chart inside the proof of the open and dense assertion. -/
theorem lemma_3_1_with_tube [∀ z, T2Space (F z)]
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
    (∀ z m, FiniteType (D.curve z) m →
      ∃ (V : Set (F z)) (Φ : F z → ℝ), IsOpen V ∧ D.curve z ⊆ V ∧
        ANNS.ChapterV.Strong (V \ D.curve z) Φ ∧ ANNS.ChapterV.NormalizedAt (D.curve z) m Φ) →
    ∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j := by
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  intro finiteType G hm hf
  refine lemma_3_1_of_anns D W k hr hm hf ?_
  rintro z ⟨m,h⟩
  exact Tube.localTube (k z) (hr z) (h.2.1.mono h.1)

/-- All the fibers have tubular coordinates before any dynamical or
potential-theoretic input. Use these coordinates in the density argument. -/
theorem theorem_1_2_with_tube (D : SuspensionCharts X S)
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
    (∀ z m, FiniteType (T.curve z) m →
      ∃ (V : Set (F z)) (Φ : F z → ℝ), IsOpen V ∧ T.curve z ⊆ V ∧
        ANNS.ChapterV.Strong (V \ T.curve z) Φ ∧ ANNS.ChapterV.NormalizedAt (T.curve z) m Φ) →
    (∀ z, SquareRetraction (W z) (T.curve z) → gamma z → ¬ Linearizable z) →
    (∀ z, ¬ RootParameter z → ¬ Linearizable z →
      ∀ V : Set (F z), IsOpen V → T.curve z ⊆ V →
      ∀ Φ : F z → WithTop ℝ, ContinuousOn Φ V → pshOn z (V \ T.curve z) Φ →
      ∀ y ∈ T.curve z, Φ y ≠ ⊤) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      gamma z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)}) := by
  obtain ⟨W,k,hw,hi,hret,h⟩ := theorem_1_2_of_anns D M U ho he
  refine ⟨W,k,hw,hi,hret,?_⟩
  let := D.pure.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  let : T2Space K := M.embedding.t2Space
  intro flat pshOn finiteType gamma
  obtain ⟨h₁,hf,hinf,hd⟩ := h
  have ht (z : Circle) : LocalLineTube (T.curve z) := by
    let : T2Space (F z) := (T.embedding z).t2Space
    exact Tube.localTube (k z) (hret z) (h₁ z)
  exact ⟨h₁,ht,hf,hinf,fun hko => hd hko (fun z _ => ht z)⟩

end DivisorNeighborhoods.Gamma
