module

public import Bridges.TracePLSurfaceV7

/-!
# Resolution for the singular components in (2.8)

Only the existence of a resolution is external. On each contributing
singular component, we apply it to the reduced subspace of pure dimension
n - 1. Neither a resolution of the ambient manifold nor a normal crossings
condition on the exceptional set is required.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open CategoryTheory Set
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration
open Reduction Resolution LocRingSpC
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000

/-- The geometric existence statement used in dimension d. The inverse
image of the regular part is dense, so no entire component is exceptional. -/
def SingularResolution (d : ℕ) : Prop :=
  ∀ R : LocRingSpC, IsComplexSpace R → Reduced R →
    Branches.GloballyIrreducible R → Dimension.Pure R d → (singular R).Nonempty →
    ∃ (T : LocRingSpC) (ρ : T ⟶ R), IsComplexManifold T ∧
      IsProperMap ρ.val.base ∧ IsoOver ρ (smoothOpen R) ∧ Dense (ρ.val.base ⁻¹' regular R)

/-- ANNS III.2.72 supplies precisely the properties used here. -/
theorem SingularResolution.of_anns (d : ℕ) (input : DesingularizationInput) :
    SingularResolution d := by
  intro R hs hr _ _ _
  obtain ⟨T,ρ,g,a,hi,_⟩ := remark_2_72 input hs hr
  exact ⟨T,ρ,g,a.proper,hi,by simpa only [singular_eq,compl_compl] using a.dense⟩

attribute [local instance] OpenLift.incl_open

/-- Properness and the isomorphism over the dense regular part imply
surjectivity. The singular locus is analytic by ANNS III.2.52. -/
theorem modification_of_resolution {R T : LocRingSpC} {ρ : T ⟶ R}
    (hs : IsComplexSpace R) (hr : Reduced R) (g : IsComplexManifold T)
    (hp : IsProperMap ρ.val.base) (hi : IsoOver ρ (smoothOpen R))
    (hd : Dense (ρ.val.base ⁻¹' regular R)) : Modification.Over ρ (singular R) := by
  obtain ⟨e,he⟩ := hi
  have him : (singular R)ᶜ ⊆ range ρ.val.base := by
    intro x hx
    rw [singular_eq,compl_compl] at hx
    obtain ⟨y,hy⟩ := (underlyingHomeo e).surjective (⟨x,hx⟩ : smoothOpen R)
    refine ⟨(inclusion T (preOpen ρ (smoothOpen R))).val.base y,?_⟩
    exact (congrArg (fun f : T.restrict (preOpen ρ (smoothOpen R)) ⟶ R =>
      f.val.base y) he.symm).trans (congrArg (inclusion R (smoothOpen R)).val.base hy)
  have onto : Function.Surjective ρ.val.base :=
    fun x => closure_minimal him hp.isClosedMap.isClosed_range (dense_outside hs hr x)
  refine ⟨example_2_31_i g,hs,Components.manifold_reduced g,hr,hp,onto,
    (theorem_2_52 hs).2.1,?_,_,inclusion T (preOpen ρ (smoothOpen R)),inferInstance,?_,?_⟩
  · rwa [singular_eq,compl_compl]
  · rw [OpenLift.incl_range,singular_eq,compl_compl]
    rfl
  rw [← he]
  have := Modification.iso_open e
  exact Modification.comp_open _ _

namespace Frame

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {W : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    {e : Equations Y L} {i : I} (F : Frame e i)

/-- Construct the previously required integration sources on the singular
components of the reduced zero locus of the actual equation. -/
theorem singularSources_of_resolution (resolve : SingularResolution (n-1)) :
    F.SingularSources := by
  rintro Z hz ⟨_,⟨z,hz',rfl⟩,_⟩
  have h := example_2_31_i F.patch.h
  obtain ⟨_,hs,hr,_⟩ := Reduction.canonical h hz.1.1
  have hi := (Components.canonical_iff h hz.1.1).mpr hz.1.2.1
  rw [← F.zeros_eq] at hz
  let P : Weil.Component F.patch.R :=
    ⟨Z,Principal.prime_component F.patch.h ((Principal.regular_section F.patch.h F.f).mpr F.regular) hz⟩
  have hd : Dimension.Pure (subspace F.patch.R Z) (n-1) :=
    ⟨⟨z⟩,(DivisorCurrent.prime_dimension F.patch.h F.patch.a P).2⟩
  obtain ⟨T,ρ,g,hp,hu,hden⟩ := resolve _ hs hr hi hd ⟨z,hz'⟩
  exact ⟨T,ρ,g,modification_of_resolution hs hr g hp hu hden⟩

/-- Use normalization in dimension two and the identity on smooth
components in higher dimension, even at crossings. -/
theorem sources_of_resolution (hn : 2 ≤ n) (resolve : 3 ≤ n → SingularResolution (n-1)) :
    F.Sources :=
  F.sources_of_dimension hn fun h => F.singularSources_of_resolution (resolve h)

end Frame
end DivisorNeighborhoods.Trace.PL
