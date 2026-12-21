module

public import Bridges.Normalized.Type
public import Bridges.Normalized.Application

/-!
# Lemma 3.1 and Theorem 1.2 in the type convention of ANNS IV

The input to Ueda's construction now uses the exact finite type m for the
exponent 2m. The potential construction and the Koike–Ogawa results remain
inputs. The comparison of types on every fiber precedes those assumptions.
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

/-- Use the type appearing in the Koike–Ogawa conclusion to index the
potential of Lemma 3.1, keeping the two conditions on the same function. -/
theorem lemma_3_1_of_anns [∀ z, T2Space (F z)]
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
    (∀ z, finiteType z → LocalLineTube (D.curve z)) →
    (∀ z m, FiniteType (D.curve z) m →
      ∃ (V : Set (F z)) (Φ : F z → ℝ), IsOpen V ∧ D.curve z ⊆ V ∧
        ANNS.ChapterV.Strong (V \ D.curve z) Φ ∧ ANNS.ChapterV.NormalizedAt (D.curve z) m Φ) →
    ∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j := by
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  intro finiteType G hm hf ht hn
  refine lemma_3_1 D.radius (fun _ => StrongBoundary) finiteType D.continuous_radius
    hm.smoothFiberCharts.toFiberCharts (fun z => hf z (hr z)) ?_
  intro z hz
  apply NormalizedPotential.finiteTypeData (k z) (hr z)
    (D.continuous_radius z) (D.zero_set z) (ht z hz)
  obtain ⟨m,hm⟩ := hz
  obtain ⟨V,Φ,ho,hv,hΦ,he⟩ := hn z m hm
  exact ⟨m,V,Φ,hm.1,ho,hv,hΦ,he⟩

/-- The uncorrected equations give order one on every fiber. The comparison
of the finite and infinite types is therefore unconditional on the given
suspension. In the density conclusion class gamma is expressed by infinite
type in ANNS and the absence of a flat neighborhood. -/
theorem theorem_1_2_of_anns (D : SuspensionCharts X S)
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
    (∀ z m, FiniteType (T.curve z) m ↔ VersionSeven.intrinsicType (k z) (T.curve z) = ↑m) ∧
    (∀ z, InfiniteType (T.curve z) ↔ VersionSeven.intrinsicType (k z) (T.curve z) = ⊤) ∧
    ((∀ z, SquareRetraction (W z) (T.curve z) → holonomy z 0 = 0 → HasDerivAt (holonomy z) (z : ℂ) 0 →
      RootParameter z → (∀ m : ℕ, 0 < m → ¬ ((holonomy z)^[m] =ᶠ[𝓝 (0 : ℂ)] id)) →
      finiteType z) →
    (∀ z, finiteType z → LocalLineTube (T.curve z)) →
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
  obtain ⟨W,k,hw,hi,hret,h⟩ := theorem_1_2_of_normalized D M U ho he
  refine ⟨W,k,hw,hi,hret,?_⟩
  let := D.pure.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  intro flat pshOn finiteType gamma
  have hone (z : Circle) := D.first_order M ho (he z) (hw z) (hi z)
  refine ⟨fun z => (hret z).hasOrder (k z) Nat.one_pos (hone z),
    fun z => (hret z).finite_iff_value (k z) (hone z),
    fun z => (hret z).infinite_iff_top (k z),?_⟩
  intro hf ht hn hiii hko
  have hfin (z : Circle) : finiteType z ↔ VersionSeven.intrinsicType (k z) (T.curve z) ≠ ⊤ :=
    (hret z).finite_iff_ne_top (k z) (hone z)
  have hg (z : Circle) :
      ClassGamma (fun y => VersionSeven.intrinsicType (k y) (T.curve y) ≠ ⊤) flat z ↔ gamma z := by
    change (¬ (VersionSeven.intrinsicType (k z) (T.curve z) ≠ ⊤) ∧ ¬ flat z) ↔
      InfiniteType (T.curve z) ∧ ¬ flat z
    rw [not_not,(hret z).infinite_iff_top (k z)]
  have hp (z : Circle) (hz : finiteType z) : NormalizedPotential (T.curve z) := by
    obtain ⟨m,hm⟩ := hz
    obtain ⟨V,Φ,hV,hc,hΦ,hN⟩ := hn z m hm
    exact ⟨m,V,Φ,hm.1,hV,hc,hΦ,hN⟩
  have hd := h (fun z hr h₀ h₁ hz hi' => (hfin z).mp (hf z hr h₀ h₁ hz hi'))
    (fun z hz => ht z ((hfin z).mpr hz)) (fun z hz => hp z ((hfin z).mpr hz))
    (fun z hr hz => hiii z hr ((hg z).mp hz)) hko
  apply hd.mono
  rintro z ⟨hnr,hnt,hs,hc,hk,hg',hb⟩
  exact ⟨hnr,hnt,hs,hc,hk,(hg z).mp hg',hb⟩

end DivisorNeighborhoods.Gamma
