module

public import Bridges.Normalized.SmoothCurve
public import ANNSUeda.Order

/-!
# A transverse equation in the paper generates the full ideal of the curve

Use the principal stalk theorem for a hypersurface on a complex surface.
Transversality makes the quotient by a local generator a unit, so the
prescribed equation itself can be used in the ANNS defining cover.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.SurfaceModel
open ANNS.ChapterIII ComplexTangent Filter Set Ueda
open ANNS.ChapterIV.SmoothCurve VersionSeven.CurveEquations
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] paired manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (H 2) X] {C : Set X}

theorem hol (a : Transverse C) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ a.f a.V := by
  intro y hy
  exact ((a.hol.contMDiffAt (a.isOpen.mem_nhds hy)).comp y (ofPair y)).contMDiffWithinAt

variable [IsManifold 𝓘(ℂ,H 2) ∞ X]

theorem generates (a : Transverse C) (x : X) (hx : x ∈ C ∩ a.V) :
    Ideal.span {Main.scalarPointGerm a.V a.isOpen a.f (hol a) x hx.2} = ideal C x := by
  let F := Main.scalarPointGerm a.V a.isOpen a.f (hol a) x hx.2
  have hp : (ideal C x).IsPrincipal :=
    Ueda.Oka.stalk_principal_of_hypersurface C x hx.1 a.V a.isOpen hx.2 a.f (hol a)
      (fun y hy => (a.locus y hy).symm)
  obtain ⟨w,hw⟩ := Submodule.IsPrincipal.principal (ideal C x)
  have hw' : w ∈ ideal C x := hw.symm ▸ Submodule.mem_span_singleton_self _
  have hF : F ∈ ideal C x := by
    apply (mem_centerStalkIdeal_representative _ _ _ _ a.f rfl).mpr
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (a.isOpen.mem_nhds hx.2)]
      with y hy hV using (a.locus y hV).mp hy
  rw [show ideal C x = Ideal.span {w} from hw] at hF ⊢
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hF
  obtain ⟨u,hu,hu'⟩ := w.property
  obtain ⟨v,hv,hv'⟩ := b.property
  have hz := ((mem_centerStalkIdeal_representative _ _ _ _ u hu).mp hw').self_of_nhdsWithin hx.1
  have he : a.f =ᶠ[𝓝 x] fun y => u y * v y := by
    have hh := congrArg Subtype.val hb
    change (a.f : Germ (𝓝ˢ ({x} : Set X)) ℂ) = w.val * b.val at hh
    rw [← hu,← hv] at hh
    simpa only [nhdsSet_singleton] using Germ.coe_eq.mp hh
  rw [nhdsSet_singleton] at hu' hv'
  have hn : v x ≠ 0 := factor_ne_of_transverse
    (hu'.mono fun y hy => hy.comp y (toPair y))
    (hv'.mono fun y hy => hy.comp y (toPair y))
    he hz (a.regular x hx.2 hx.1)
  have hunit : IsUnit b := by
    apply isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ,ℂ × ℂ) x b
    rwa [holomorphicValue_representative _ b v hv _ _]
  change Ideal.span {F} = _
  rw [hb,Ideal.span_singleton_mul_right_unit hunit]

end DivisorNeighborhoods.Gamma.SurfaceModel
