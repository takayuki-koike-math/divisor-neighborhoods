module

public import Bridges.Normalized.Expression
public import Bridges.Normalized.SmoothCurve

/-!
# From the ANNS local formula to Lemma 3.1 and Theorem 1.2

Use the section of the suspension for regularity of the curve. Compactness
supplies a finite family of product charts. The radial change, level sets,
and connected boundary are those of the existing v7 proof.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] SurfaceModel.paired SurfaceModel.manifold

/-- The finite-type input of Lemma 3.1, including the boundary sign. -/
theorem NormalizedPotential.finiteTypeData {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Atlas X} (k : A.Pure 2) {C : Set X} (hr : SquareRetraction A C)
    {ρ : X → ℝ} (hc : Continuous ρ) (hz : {x | ρ x = 0} = C) :
    letI := k.charted
    letI := k.complex ∞
    LocalLineTube C → NormalizedPotential C → FiniteTypeData ρ StrongBoundary := by
  let := k.charted
  let := k.complex ∞
  intro ht hn
  have hs : SquareCurve C := by
    obtain ⟨_,_,_,hs,_,rfl⟩ := hr
    exact ⟨hs.toEmbedding.embedding.toHomeomorph⟩
  have he := hn.expressions (hr.smooth k) hs.geometry.1.isClosed
  have hp := (he.finite hs.geometry.1).localTube hs ht hz
  obtain ⟨hY,S,t,s,W,Φ,ψ,ℓ,P,hℓ,ha,hf,hL⟩ := hp.toTubularPotential.strictPotential
  exact FiniteTypeData.of_strict_potential hc hY P hℓ ha hf hL

variable {X : Type} [TopologicalSpace X] {S : TopologicalSpace.Opens ℂ}
    [T2Space X] [SigmaCompactSpace X]
    {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}

/-- Lemma 3.1. The openness argument uses the existing transport of
the domains. The finite-type case gives membership for every root of
unity, hence density, for every tube index. -/
theorem lemma_3_1_of_normalized [∀ z, T2Space (F z)]
    (D : ClosedTubes F K) (W : ∀ z, Atlas (F z)) (k : ∀ z, (W z).Pure 2)
    (hr : ∀ z, SquareRetraction (W z) (D.curve z)) :
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    letI : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
    let finiteType := fun z => VersionSeven.intrinsicType (k z) (D.curve z) ≠ ⊤
    let G := goodSet D.radius (fun _ => StrongBoundary)
    JointTransport D →
    (∀ z, SquareRetraction (W z) (D.curve z) → holonomy z 0 = 0 →
      HasDerivAt (holonomy z) (z : ℂ) 0 → RootParameter z →
      (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) → finiteType z) →
    (∀ z, finiteType z → LocalLineTube (D.curve z)) →
    (∀ z, finiteType z → NormalizedPotential (D.curve z)) →
    ∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j := by
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  intro finiteType G hm hf ht hn
  exact lemma_3_1 D.radius (fun _ => StrongBoundary) finiteType D.continuous_radius
    hm.smoothFiberCharts.toFiberCharts (fun z => hf z (hr z))
    (fun z hz => NormalizedPotential.finiteTypeData (k z) (hr z)
      (D.continuous_radius z) (D.zero_set z) (ht z hz) (hn z hz))

/-- Theorem 1.2 with the analytic input expressed solely in terms of
ANNS Strong and NormalizedAt. The two Koike–Ogawa steps, the boundedness
input, the smooth tube and the finite-type potential are still conditional. -/
theorem theorem_1_2_of_normalized (D : SuspensionCharts X S)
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
    let finiteType := fun z => VersionSeven.intrinsicType (k z) (T.curve z) ≠ ⊤
    (∀ z, SquareRetraction (W z) (T.curve z) → holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z) →
    (∀ z, finiteType z → LocalLineTube (T.curve z)) →
    (∀ z, finiteType z → NormalizedPotential (T.curve z)) →
    (∀ z, SquareRetraction (W z) (T.curve z) → ClassGamma finiteType flat z → ¬ Linearizable z) →
    (∀ z, ¬ RootParameter z → ¬ Linearizable z →
      ∀ V : Set (F z), IsOpen V → T.curve z ⊆ V →
      ∀ Φ : F z → WithTop ℝ, ContinuousOn Φ V → pshOn z (V \ T.curve z) Φ →
      ∀ y ∈ T.curve z, Φ y ≠ ⊤) →
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      ClassGamma finiteType flat z ∧ HasBasis (T.radial z) StrongBoundary ∧
      BoundedPSH (T.radial z) (pshOn z)} := by
  obtain ⟨W,k,hw,hi,hret,h⟩ := theorem_1_2_of_orders D M U ho he
  refine ⟨W,k,hw,hi,hret,?_⟩
  let := D.pure.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  let : T2Space K := M.embedding.t2Space
  let : ∀ z, T2Space (F z) := fun z => (T.embedding z).t2Space
  intro flat pshOn finiteType hfinite ht hn hiii hko
  refine h hfinite ht ?_ hiii hko
  intro z hz
  exact (hn z hz).expressions ((hret z).smooth (k z)) (T.square z).geometry.1.isClosed

end DivisorNeighborhoods.Gamma
