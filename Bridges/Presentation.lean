module

public import Bridges.Reference
public import Bridges.DivisorData
public import Bridges.Gluing

/-!
# Presentation of the comparison bundle for Lemma 4.1

The unitary factor in the comparison bundle changes the transition
functions but preserves their norms. Work on any common refinement.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}

open Bundle
open scoped Bundle
variable (cover : ∀ x : M, ∃ i, x ∈ W i)

open ANNS.HermitianMetric
open scoped ComplexConjugate
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

variable {R : Type} {V : R → Set M} {C : Flat.LineCocycle (E := E) V}
    {A : Jet.DivisorData (E := E) Y m}

/-- Common refinement on which the two line cocycles have transitions
of equal norm. This property includes the comparison with a unitary flat
extension. -/
structure EqualNormRefinement (L : Flat.LineCocycle (E := E) W)
    (C : Flat.LineCocycle (E := E) V) where
  index : R → J
  sub : ∀ i, V i ⊆ W (index i)
  equal_norm : ∀ i j x, x ∈ V i ∩ V j → ‖C.g i j x‖ = ‖L.g (index i) (index j) x‖

namespace EqualNormRefinement
variable (B : EqualNormRefinement L C) (D : Equations Y L) (H : Reference L)

def presentation (B : EqualNormRefinement L C) (D : Equations Y L) (H : Reference L)
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj}) :
    Gluing.Presentation A C (H.metric cover) (D.sectionD cover) where
  w i := D.w (B.index i)
  hol i := (D.hol _).mono (B.sub i)
  ideal i y hy := hA (B.index i) y (B.sub i hy)
  r i := H.r (B.index i)
  pos i x hx := H.pos _ _ (B.sub i hx)
  smooth i := (H.smooth _).mono (B.sub i)
  change i j x hx := by
    rw [B.equal_norm i j x hx]
    exact H.change _ _ x ⟨B.sub i hx.1,B.sub j hx.2⟩
  section_sq i x hx := H.radius_sq cover D (B.sub i hx)

variable [T2Space M] {U : R → Set M}
    {t : Ueda.Flat.Cocycle (fun j => (Subtype.val : Y → M) ⁻¹' U j)}
    {S : Type}

def comparison (L : Flat.LineCocycle (E := E) W)
    (a : Ueda.Flat.NeighborhoodCocycleExtension Y U t S)
    (f : S → J) (hf : ∀ i, a.domain i ⊆ W (f i)) :
    EqualNormRefinement L (Flat.comparison L a f hf) where
  index := f
  sub := hf
  equal_norm i j x _ := by
    change ‖L.g (f i) (f j) x / a.transition.toComplex a.domain i j x‖ = _
    rw [norm_div,a.transition.toComplex_unit a.domain i j x,div_one]

end EqualNormRefinement

namespace Equations
variable (D : Equations Y L) (H : Reference L) (B : EqualNormRefinement L C)

omit [IsScalarTower ℝ ℂ E] in
include D H B in
theorem prepare [FiniteDimensional ℂ E] (hY : IsCompact Y) (hne : Y.Nonempty) :
    ∃ (m : ℕ) (A : Jet.DivisorData (E := E) Y m),
      Nonempty (Gluing.Presentation A C (H.metric cover) (D.sectionD cover)) ∧
      ∃ y, A.ideal y ≠ ⊥ := by
  obtain ⟨k,a,ha⟩ := D.divisor_data hY (fun x _ => mem_iUnion.mpr (cover x))
  refine ⟨k,a,⟨B.presentation cover D H ha⟩,?_⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := cover x
  refine ⟨⟨x,hx⟩,?_⟩
  rw [ha i _ hi,Ne,Ideal.span_singleton_eq_bot]
  exact D.germ_ne hi hx

end Equations
end DivisorNeighborhoods
