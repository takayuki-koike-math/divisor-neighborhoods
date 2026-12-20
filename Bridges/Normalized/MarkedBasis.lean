module

public import Bridges.Normalized.MarkedApplication
public import Bridges.Normalized.MarkedMotion

/-!
# Lemma 3.1 and parts (1) and (2) of Theorem 1.2

Carry out the open dense argument for the metric of the given family.
No estimate on plurisubharmonic functions enters these assertions.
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

/-- The radius here is the rescaled squared norm of the canonical
section used for the sets G in §3. Its zero set is the given curve. -/
theorem theorem_1_2_first_two (D : SuspensionCharts X S) (P : PeriodMarking D)
    (M : TubeMap T (range D.zero)) (U : Set X) (ho : IsOpen U)
    (he : ∀ z, Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)}) :
    ∃ W : ∀ z, Atlas (F z), ∃ k : ∀ z, (W z).Pure 2,
    (∀ z, (W z).Regular D.atlas (M.total z)) ∧
    (∀ z, Immersive (k z) D.pure (M.total z)) ∧
    (∀ z, SquareRetraction (W z) (T.curve z)) ∧
    letI := D.pure.charted
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    letI : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
    ∃ C : ClosedTubes F K, (∀ z, C.curve z = T.curve z) ∧
    let G := goodSet C.radius (fun _ => StrongBoundary)
    (∀ j : ℕ, IsOpen (G j) ∧ Dense (G j) ∧ ∀ z, RootParameter z → z ∈ G j) ∧
    Dense {z : Circle | ¬ RootParameter z ∧ ¬ TorsionNormal z ∧
      SquareCurve (T.curve z) ∧ ConnectedSpace (F z) ∧ NoncompactSpace (F z) ∧
      InfiniteType (T.curve z) ∧ ¬ FlatNeighborhood (T.curve z) ∧
      HasBasis (C.radius z) StrongBoundary ∧ ¬ Linearizable z} := by
  obtain ⟨W,k,hw,hi,hr,h⟩ := theorem_1_2_of_marking D P M U ho he
  refine ⟨W,k,hw,hi,hr,?_⟩
  let := D.pure.charted
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ∞ (F z) := fun z => (k z).complex ∞
  let : T2Space K := M.embedding.t2Space
  let : ∀ t, T2Space (F t) := fun t => (T.embedding t).t2Space
  obtain ⟨hmatch,_,hinf,hlin,_⟩ := h
  obtain ⟨C,hC,hm⟩ := closed_family D M ho he k hw hi
  refine ⟨C,hC,?_⟩
  intro G
  have hG := lemma_3_1_of_marked_fibers C W k
    (fun z => by rw [hC]; exact hr z) hm (fun z _ => by rw [hC]; exact hmatch z)
  refine ⟨hG,?_⟩
  apply (dense_goodParameters G (fun j => (hG j).1) (fun j => (hG j).2.2)).mono
  rintro z ⟨hz,hn⟩
  have hb := (hasBasis_iff_mem_goodSet C.radius (fun _ => StrongBoundary) z
    (C.continuous_radius z) (C.nonneg_radius z) (C.compact_radius z)).mpr hz
  have hβ : ¬ FlatNeighborhood (T.curve z) := by
    intro hflat
    obtain ⟨V,hV,hv,hex⟩ := hflat.exclusion (C.radius z)
    obtain ⟨W',hw',hsub⟩ := hb V hV (by rw [C.zero_set,hC]; exact hv)
    exact hex W' hw' hsub
  obtain ⟨hco,hno⟩ := T.surface z
  exact ⟨hn,mt (torsionNormal_iff z).mp hn,T.square z,hco,hno,
    hinf z hn,hβ,hb,hlin z ⟨hinf z hn,hβ⟩⟩

end DivisorNeighborhoods.Gamma
