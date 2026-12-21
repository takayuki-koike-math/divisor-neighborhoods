module

public import Bridges.TraceSupportComparison
public import Bridges.TraceAmbientZero
public import Bridges.BetaApplication
public import Bridges.BetaNormal
public import Bridges.BetaOrder

/-! # Consequences immediately after Theorem 1.1

First evaluate the ambient pairing, without choosing a pseudoconvex
domain. Next use the equality case on the given domain. Finally specialize
to a smooth reduced curve and the neighborhood definition of class (β).
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterII ANNS.AlgebraicTopology
open CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas BaseMap
attribute [local instance] OrderedCech.has_ext

namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture RealClass Set
open scoped Topology Manifold ContDiff
set_option maxRecDepth 6400

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (p : A.Pure n) (D : Weil.Divisor A.object)
    (hd : Weil.Effective D) (hk : IsCompact (supportOf A D))

variable (hy : IsConnected (supportOf A D))

section Degree

include hy in
/-- The real class in constant-sheaf cohomology suffices even for
singular and reducible support. -/
theorem q_zero_of_real_chern (hn : 2 ≤ n) (h : RealChernZero p D hd hk) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X} (hkX : kX.IsKahler), AmbientQZero p D hn hd hkX := by
  intro kX hkX
  obtain ⟨s⟩ := smoothFlatNear_of_real p D hd hk h
  exact ambient_q_zero p D hn hd hk hy hkX s

include hy in
/-- Ordinary singular cohomology version, with the precise condition
on the comparison map. -/
theorem q_zero_of_singular_chern_of_comparison (hn : 2 ≤ n)
    (hi : ComparesInDegreeTwo (supportOf A D) hk) (h : SingularRealChernZero p D hd hk) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X} (hkX : kX.IsKahler), AmbientQZero p D hn hd hkX :=
  q_zero_of_real_chern p D hd hk hy hn (real_of_singular p D hd hk hi h)

include hy in
/-- The statement after Theorem 1.1, with ordinary singular cohomology.
Local contractibility and the comparison in degree two are proved from
the local equations, including at singular points of the support. -/
theorem q_zero_of_singular_chern (hn : 2 ≤ n) (h : SingularRealChernZero p D hd hk) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X} (hkX : kX.IsKahler), AmbientQZero p D hn hd hkX :=
  q_zero_of_real_chern p D hd hk hy hn ((real_chern_zero_iff_singular p D hd hk).mpr h)

include hy in
theorem q_zero_of_singular_chern_smooth (hn : 2 ≤ n)
    (hs : IsSubmanifold A (supportOf A D)) (h : SingularRealChernZero p D hd hk) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X} (hkX : kX.IsKahler), AmbientQZero p D hn hd hkX :=
  q_zero_of_singular_chern_of_comparison p D hd hk hy hn (compares_of_smooth D hk hs) h

include hy in
theorem q_zero_of_singular_chern_retraction (hn : 2 ≤ n)
    (r : Line.Unitary.Retraction (supportOf A D)) (h : SingularRealChernZero p D hd hk) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X} (hkX : kX.IsKahler), AmbientQZero p D hn hd hkX :=
  q_zero_of_singular_chern_of_comparison p D hd hk hy hn (compares_of_retraction D hk r) h

end Degree

variable [ConnectedSpace X] (Ω : Opens X)

include hk hy in
/-- The unitary frames exist on the original domain, while the basis
consists of smaller open neighborhoods inside that domain. -/
theorem unitary_and_levi_basis (hn : 2 ≤ n)
    (hf : SpaceBundle.Flat.definition_2_123 (Neighborhood.ideal A (supportOf A D) 0).object
      (Line.onDivisor p hd 0) 1)
    (hi : supportOf A D ⊆ Ω) (hc : IsConnected (Ω : Set X))
    (hkΩ : IsCompact (closure (Ω : Set X))) (he : (closure (Ω : Set X))ᶜ.Nonempty) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H n) X}, kX.IsKahler →
    LocallyPseudoconvex n Ω → FlatOn p D Ω hd ∧ LeviBasis p Ω (supportOf A D) := by
  intro kX hkX hp
  obtain ⟨s⟩ := smoothFlatNear_of_real p D hd hk (real_of_unitary p D hd hk hf)
  exact flat_and_levi_of_smoothFlatNear p D Ω hn hd hk hy hi hc hkΩ he hkX s hp

/-- Keep both clauses in the introduction. The infinite-type condition
will follow from the unitary frames on a neighborhood. -/
def ClassBeta (p : A.Pure 2) (D : Weil.Divisor A.object) (hd : Weil.Effective D) : Prop :=
  VersionSeven.intrinsicType p (supportOf A D) = ⊤ ∧ FlatNear p D hd

/-- The compact smooth curve is taken with multiplicity one. The
normal bundle is assumed only topologically trivial. -/
theorem classBeta_iff (p : A.Pure 2) (D : Weil.Divisor A.object) (hd : Weil.Effective D)
    (hk : IsCompact (supportOf A D)) (hy : IsConnected (supportOf A D))
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1) (hs : IsSubmanifold A (supportOf A D)) :
    letI := p.charted
    letI := p.complex ∞
    ∀ {kX : Kahler.Background (H 2) X}, kX.IsKahler →
    TopologicallyTrivialNormal (supportOf A D) →
    (ClassBeta p D hd ↔ HasPseudoconvexNeighborhood p (supportOf A D)) := by
  let := p.charted
  let := p.complex ∞
  let : CompactSpace (supportOf A D) := isCompact_iff_compactSpace.mp hk
  intro kX hkX h
  let W := WeilFrames.choose A hd
  let c := onSet (W.frames.bundle p) W.cover (supportOf A D)
  have hz := complex_zero_of_trivial (X := TopCat.of (supportOf A D)) c
    (trivial_of_normal p D hd hk hred hs h)
  obtain ⟨s⟩ := smoothFlatNear_of_complex_zero (W.frames.bundle p) W.cover hk hz
  have hiff := classBeta_iff_of_smoothFlatNear p D le_rfl hd hk hy hkX s
  refine ⟨fun hb => hiff.mp hb.2,fun hp => ?_⟩
  have hf := hiff.mpr hp
  exact ⟨intrinsicType_of_flatNear p D hd hk hred hs hf,hf⟩

end DivisorNeighborhoods.Trace
