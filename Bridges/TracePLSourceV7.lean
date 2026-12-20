module

public import Bridges.TraceVolumeV7

/-!
# Integration over the components of the reduced support in (2.8)

The support of the ANNS Weil divisor on each patch is the inverse
image of Y. At a regular point of this support its germ agrees with
that of the unique component passing through the point. The identity
map supplies the ANNS integration source on each smooth component.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.PL
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry Integration
open scoped Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    {I : Type} {W : I → Set X} {Y : Set X}
    {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) W}
    {e : Equations Y L} {i : I} (F : Frame e i)

namespace Frame

/-- The reduced support on the patch is fixed by the equations of D. -/
theorem zeros_eq :
    Along.zeros (Along.Family.ofSection F.patch.R F.f) = F.patch.j ⁻¹' Y := by
  ext x
  have hx : F.patch.j x ∈ W i := F.range ▸ Set.mem_range_self x
  have he : x ∈ Along.zeros (Along.Family.ofSection F.patch.R F.f) ↔ Lelong.value F.f x = 0 :=
    Along.value_zero_iff (f := F.f) (fun _ => Associated.refl _) ⟨x,trivial⟩
  rw [he,F.value,mem_preimage,e.support i _ hx]

theorem support_eq :
    Weil.support (Lelong.div F.patch.h F.f F.regular) = F.patch.j ⁻¹' Y := by
  rw [Lelong.div,Principal.support,F.zeros_eq]

/-- Nonzero multiplicity picks out precisely the components of Y here. -/
theorem component_iff (P : Weil.Component F.patch.R) :
    (Lelong.div F.patch.h F.f F.regular).val P ≠ 0 ↔
      P.val ∈ Components.components F.patch.R (F.patch.j ⁻¹' Y) := by
  rw [← F.zeros_eq]
  exact Principal.amount_component F.patch.h
    ((Principal.regular_section F.patch.h F.f).mpr F.regular) P

/-- At a regular point of the reduced support, the germ of every
component through that point is the entire support germ. -/
theorem component_germ (P : Weil.Component F.patch.R)
    (hp : (Lelong.div F.patch.h F.f F.regular).val P ≠ 0)
    {x : F.patch.R.space} (hx : x ∈ P.val)
    (hr : x ∈ Reduction.regularPart F.patch.R (F.patch.j ⁻¹' Y)) :
    F.patch.j ⁻¹' Y =ᶠ[𝓝 x] P.val := by
  let R := F.patch.R
  let D := Lelong.div F.patch.h F.f F.regular
  rw [← F.support_eq] at hr ⊢
  have h := example_2_31_i F.patch.h
  obtain ⟨_,hs⟩ := SmoothLocus.regularPart_iff.mp hr
  have hi := hs.irreducible h (Branches.analytic_all.mp (Weil.analytic_support h D) x)
  obtain ⟨Q,_,hq⟩ := Principal.covered h hi (fun Q : Weil.Component R => Q.val)
    (Weil.finite_through D x) (fun Q => Q.property.1) (setGerm_eq.mpr (Weil.support_near D x)).le
  have hle : ∀ᶠ y in 𝓝 x, y ∈ Weil.support D → y ∈ Q.val := Branches.set_le.mp hq
  have he : P = Q := Principal.prime_eq F.patch.h (P := P) (Q := Q)
    (P.property.2.1.identity h P.property.1 Q.property.1 hx
      (hle.mono fun _ hy hy' => hy ⟨P,hp,hy'⟩))
  subst Q
  filter_upwards [hle] with y hy
  exact ⟨hy,fun hy' => ⟨P,hp,hy'⟩⟩

theorem singular_subset (P : Weil.Component F.patch.R)
    (hp : (Lelong.div F.patch.h F.f F.regular).val P ≠ 0) :
    Reduction.singularPart F.patch.R P.val ⊆
      Reduction.singularPart F.patch.R (F.patch.j ⁻¹' Y) := by
  have ha : AnalyticSubset F.patch.R (F.patch.j ⁻¹' Y) := by
    rw [← F.zeros_eq]
    exact Along.analytic_zeros _
  rw [Reduction.parts P.property.1,Reduction.parts ha]
  rintro x ⟨hx,hn⟩
  refine ⟨((F.component_iff P).mp hp).1.2.2 hx,fun hr => hn ?_⟩
  obtain ⟨k,hk⟩ := SmoothLocus.regularPart_iff.mp hr
  exact SmoothLocus.regularPart_iff.mpr ⟨k,(SmoothLocus.congr (F.component_germ P hp hx hr)).mp hk⟩

/-- It suffices to supply a proper smooth source for the singular
components of the reduced support. No multiplicity occurs here. -/
def SingularSources : Prop :=
  ∀ Z ∈ Components.components F.patch.R (F.patch.j ⁻¹' Y),
    (Reduction.singularPart F.patch.R Z ∩
      Reduction.singularPart F.patch.R (F.patch.j ⁻¹' Y)).Nonempty →
    Nonempty (Source F.patch.R Z)

theorem sources (hs : F.SingularSources) : F.Sources := by
  intro P hp
  by_cases hsing : (Reduction.singularPart F.patch.R P.val).Nonempty
  · obtain ⟨x,hx⟩ := hsing
    exact hs P.val ((F.component_iff P).mp hp) ⟨x,hx,F.singular_subset P hp hx⟩
  refine ⟨smooth_source ?_⟩
  apply (manifold_iff_nonSingular
    (Reduction.canonical (example_2_31_i F.patch.h) P.property.1).2.1).mpr
  intro x
  by_contra hx
  exact hsing ⟨_,x,hx,rfl⟩

theorem singularSources_of_smooth
    (hs : IsComplexManifold (subspace F.patch.R (F.patch.j ⁻¹' Y))) :
    F.SingularSources := by
  rintro Z _ ⟨_,_,x,hx,rfl⟩
  exact (hx ((manifold_iff_nonSingular (example_2_31_i hs)).mp hs x)).elim

end Frame
end DivisorNeighborhoods.Trace.PL
