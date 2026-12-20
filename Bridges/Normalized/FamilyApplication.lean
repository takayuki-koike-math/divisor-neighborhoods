module

public import Bridges.Normalized.FamilyProjection

/-!
# Theorem 1.2 on the constructed suspension

Specialize the argument with period labels to the threefold over the
annulus. The closed family of tubes and its inclusion are still inputs.
Only the last assertion uses the implication of Koike–Ogawa 1.5.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

variable {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

theorem parameter_level (z : Circle) :
    charts.projection ⁻¹' {(z : ℂ)} = param ⁻¹' {⟨_,circular z⟩} := by
  ext x
  simp only [mem_preimage,mem_singleton_iff,projection_eq]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- Lemma 3.1 and Theorem 1.2 (1)–(2) for the given tube family. -/
theorem first_two
    (M : TubeMap T (range charts.zero)) (U : Set Total) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ param ⁻¹' {⟨_,circular z⟩}) :
    ∃ W : ∀ z, Atlas (F z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular charts.atlas (M.total z)) ∧
    (∀ z, Immersive (k z) charts.pure (M.total z)) ∧
    (∀ z, SquareRetraction (W z) (T.curve z)) ∧
    letI := charts.pure.charted
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    letI : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
    ∃ C : ClosedTubes F K, (∀ z, C.curve z = T.curve z) ∧
    let G := goodSet C.radius (fun _ => StrongBoundary)
    (∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j) ∧
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      InfiniteType (T.curve z) ∧ ¬ FlatNeighborhood (T.curve z) ∧
      HasBasis (C.radius z) StrongBoundary ∧ ¬ Linearizable z} :=
  theorem_1_2_first_two charts marking M U ho (fun z => by rw [parameter_level]; exact he z)

/-- The same gluing, retaining the PSH implication for Theorem 1.2 (3). -/
theorem theorem_1_2
    (M : TubeMap T (range charts.zero)) (U : Set Total) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ param ⁻¹' {⟨_,circular z⟩}) :
    ∃ W : ∀ z, Atlas (F z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular charts.atlas (M.total z)) ∧
    (∀ z, Immersive (k z) charts.pure (M.total z)) ∧
    (∀ z, SquareRetraction (W z) (T.curve z)) ∧
    letI := charts.pure.charted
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
      BoundedPSH (T.radial z) (pshOn z)}) :=
  theorem_1_2_of_marking charts marking M U ho (fun z => by rw [parameter_level]; exact he z)

end DivisorNeighborhoods.Gamma.Family
