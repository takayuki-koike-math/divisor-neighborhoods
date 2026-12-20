module

public import Bridges.TraceResolutionV7
public import ANNS.ChapterIII.DirectDivisorIntegration

/-!
# The component integrals in the current of (2.8)

ANNS III.2.96 identifies the integral on the regular part, including
absolute convergence. III.2.98 sums the components meeting a compact
test. Apply this to the actual tests of the local Poincaré–Lelong formula.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry MeasureTheory Set
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration Source DivisorCurrent
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 280000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {U : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    {e : Equations Y L} {i : I} (F : Frame e i)

local notation "D" => Lelong.div F.patch.h F.f F.regular
local notation "Tests" => Test F.patch.h F.patch.a F.patch.C F.patch.K ((n-1)*2)

namespace Frame

/-- A choice of maps only on the components occurring in the equation. -/
abbrev ComponentMaps :=
  ∀ P : Weil.Component F.patch.R, (D).val P ≠ 0 → Source F.patch.R P.val

def componentMaps (hn : 2 ≤ n) (resolve : 3 ≤ n → SingularResolution (n-1)) :
    F.ComponentMaps := fun P hp => (F.sources_of_resolution hn resolve P hp).some

/-- ANNS III.2.96 constructs the current on the regular part. If one
also has a smooth modification, it computes this same current. -/
theorem component_integral (P : Weil.Component F.patch.R) :
    ∃! T : StrongDual ℂ Tests,
      IsIntegral F.patch.h F.patch.a F.patch.C F.patch.K P.val (n-1) T ∧
      ∀ s : Source F.patch.R P.val,
        s.Computes F.patch.h F.patch.a (s.pure (prime_dimension F.patch.h F.patch.a P).2)
          F.patch.C F.patch.K T := by
  obtain ⟨T,hT,hu⟩ := theorem_2_96_direct F.patch.h F.patch.a F.patch.C F.patch.K
    P.property.1 (prime_dimension F.patch.h F.patch.a P).2 (Nat.sub_le n 1)
  refine ⟨T,⟨hT,fun s => ?_⟩,fun S hS => hu S hS.1⟩
  exact (formula_172_iff _ _ _ _ s _ P.property.1 (Nat.sub_le n 1)).mpr hT

/-- Evaluate the local current on the regular parts, with precisely the
multiplicities of the equation and the components meeting this test. -/
theorem divisor_eq_regular_sum {T : StrongDual ℂ Tests}
    (hT : IsDivisorIntegral F.patch.h F.patch.a F.patch.C F.patch.K D T) (f : Tests) :
    T f = ∑ P ∈ (Weil.on_compact D
        (carrier F.patch.h F.patch.a F.patch.C F.patch.K f).isCompact).toFinset,
      ((D).val P : ℂ) * RegularIntegration.integral F.patch.h F.patch.a F.patch.C F.patch.K
        P.property.1 (prime_dimension F.patch.h F.patch.a P).2 f :=
  (RegularIntegration.isDivisorIntegral_iff_formula.mp hT) f _
    (carrier F.patch.h F.patch.a F.patch.C F.patch.K f).isCompact (Subset.refl _)

/-- Finite sum over the components of nonzero multiplicity meeting
the support of f. Each summand is evaluated upstairs. -/
def resolvedSum (π : F.ComponentMaps) (f : Tests) : ℂ :=
  ∑ P ∈ (Weil.on_compact D (carrier F.patch.h F.patch.a F.patch.C F.patch.K f).isCompact).toFinset,
    if hp : (D).val P ≠ 0 then
      let s := π P hp
      ((D).val P : ℂ) * s.current F.patch.h F.patch.a
        (s.pure (prime_dimension F.patch.h F.patch.a P).2) F.patch.C F.patch.K f
    else 0

/-- The divisor integral computes the sum for arbitrary component maps. -/
theorem divisor_eq_sum {T : StrongDual ℂ Tests}
    (hT : IsDivisorIntegral F.patch.h F.patch.a F.patch.C F.patch.K D T)
    (π : F.ComponentMaps) (f : Tests) : T f = F.resolvedSum π f := by
  obtain ⟨G,hG,_⟩ := id hT
  have hc := (carrier F.patch.h F.patch.a F.patch.C F.patch.K f).isCompact
  rw [hT.finite_sum hG f hc (Subset.refl _),resolvedSum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hp := ((Weil.on_compact D hc).mem_toFinset.mp hP).1
  rw [dite_eq_left hp,(hG.integral P hp).eq_current (π P hp)
    ((π P hp).pure (prime_dimension F.patch.h F.patch.a P).2)]

theorem resolvedSum_independent (π π' : F.ComponentMaps) (f : Tests) :
    F.resolvedSum π f = F.resolvedSum π' f := by
  obtain ⟨_,hT,_⟩ := remark_2_98_direct F.patch.h F.patch.a F.patch.C F.patch.K D
  exact (F.divisor_eq_sum hT π f).symm.trans (F.divisor_eq_sum hT π' f)

end Frame

variable {F}
    [MeasurableSpace X] {ν : Measure X}
    {r : ℕ} [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {J : Type} {c : J → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X} {b : H n ≃ₗ[ℂ] (Fin n → ℂ)}
    {m : Kahler.Model C (id : X → X) ν k b} {TD TD' : m.B →+ ℝ}

theorem IntegrationData.unique_current (H : IntegrationData m TD F)
    (H' : IntegrationData m TD' F) : H.T = H'.T :=
  H.divisor.unique H'.divisor

/-- The action in (2.8) on a compactly supported form, expressed entirely
in terms of regular-locus integrals on the components of the local divisor. -/
theorem IntegrationData.action_regular (H : IntegrationData m TD F)
    (v : m.B) (hc : IsCompact (m.rep.support v)) (hs : m.rep.support v ⊆ U i) :
    TD v = ∑ a, (∑ P ∈ (Weil.on_compact D
        (carrier F.patch.h F.patch.a F.patch.C F.patch.K (H.display.row v a).test).isCompact).toFinset,
      ((D).val P : ℂ) * RegularIntegration.integral F.patch.h F.patch.a F.patch.C F.patch.K
        P.property.1 (prime_dimension F.patch.h F.patch.a P).2 (H.display.row v a).test).re := by
  rw [H.action v hc hs]
  exact Finset.sum_congr rfl fun _ _ => congrArg Complex.re (F.divisor_eq_regular_sum H.divisor _)

/-- Optional comparison with the sum computed on smooth modifications. -/
theorem IntegrationData.action_components (H : IntegrationData m TD F)
    (π : F.ComponentMaps) (v : m.B) (hc : IsCompact (m.rep.support v))
    (hs : m.rep.support v ⊆ U i) :
    TD v = ∑ a, (F.resolvedSum π (H.display.row v a).test).re := by
  rw [H.action v hc hs]
  exact Finset.sum_congr rfl fun _ _ => congrArg Complex.re (F.divisor_eq_sum H.divisor π _)

variable [IsManifold 𝓘(ℂ,H n) ∞ X]

/-- The two actions may use different resolutions and test decompositions.
On the domain their extensions are compared only on compact tests. -/
theorem unique_of_integration (cover : ∀ x : X, ∃ i, x ∈ U i)
    {frames : ∀ j, Frame e j}
    (h : ∀ j, Nonempty (IntegrationData m TD (frames j)))
    (h' : ∀ j, Nonempty (IntegrationData m TD' (frames j)))
    (v : m.B) (hc : IsCompact (m.rep.support v)) : TD v = TD' v := by
  obtain ⟨s,a,he,ha⟩ := localize_test cover m L.isOpen v hc
  rw [← he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    ((h j.val).some.formula (a j) (ha j).1 (ha j).2).trans
      ((h' j.val).some.formula (a j) (ha j).1 (ha j).2).symm

end DivisorNeighborhoods.Trace.PL
