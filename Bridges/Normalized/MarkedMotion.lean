module

public import Bridges.Normalized.SuspensionTube

/-!
# The family and the motions used by Lemma 3.1

Choose one metric on the divisor bundle of the threefold. The simultaneous
submersion charts give the two parameter lifts and hence the transport
of domains near each parameter. This preparatory step is independent of
the assertions about plurisubharmonic functions on the final fibers.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma
open ANNS.ChapterIII ComplexTangent ComplexGeometry Set Projection
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

theorem closed_family {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {S : TopologicalSpace.Opens ℂ} {F : Circle → Type} [∀ z, TopologicalSpace (F z)]
    {K : Type} [TopologicalSpace K] {T : FamilyTube F K}
    (D : SuspensionCharts X S) (M : TubeMap T (range D.zero)) {U : Set X}
    (ho : IsOpen U) (he : ∀ z, Set.range (M.total z) = U ∩ D.projection ⁻¹' {(z : ℂ)})
    {W : ∀ z, Atlas (F z)} (k : ∀ z, (W z).Pure 2)
    (hw : ∀ z, (W z).Regular D.atlas (M.total z))
    (hi : ∀ z, Immersive (k z) D.pure (M.total z)) :
    letI : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
    ∃ C : ClosedTubes F K, (∀ z, C.curve z = T.curve z) ∧ JointTransport C := by
  have hy := curve_pure D.product
  let := D.pure.charted
  let := D.pure.complex ∞
  let := Gluing.real_manifold (H 3) X
  let := hy.charted
  let := hy.complex ∞
  let := Gluing.real_manifold (H 2) (range D.zero)
  let : ∀ z, ChartedSpace (H 2) (F z) := fun z => (k z).charted
  let : ∀ z, IsManifold 𝓘(ℂ,H 2) ⊤ (F z) := fun z => (k z).complex ⊤
  let : ∀ z, T2Space (F z) := fun z => (M.embedding.comp (T.embedding z)).t2Space
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (H 3) X
  obtain ⟨B⟩ := fiberAtlas D.pure k D.good_projection D.submersive M U ho he hw hi
  have hne : (range D.zero).Nonempty := by
    obtain ⟨u,hu⟩ := (T.square 1).geometry.2.nonempty
    exact ⟨M.total 1 u,(M.zero _).mpr hu⟩
  have ha := simultaneous D.pure D.smooth hy D.good_projection D.submersive
    ((product_sections D.product D.projection_product).submersive D.good_projection) hne
  have hm := M.localMotion B.submersionCharts (B.localIdentifications ha)
  obtain ⟨L⟩ := divisorEquations D.pure hy
  obtain ⟨g⟩ := (L.bundle D.pure).exists_reference L.cover
  let C := M.closed L.cover (L.equations D.pure) g
  have hc : ∀ z, C.curve z = T.curve z := M.curve L.cover (L.equations D.pure) g
  exact ⟨C,hc,hm.transport C hc rfl⟩

end DivisorNeighborhoods.Gamma
