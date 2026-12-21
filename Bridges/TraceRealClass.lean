module

public import ANNS.ChapterII.FlatChernCriterion
public import ANNS.ChapterII.FlatChernSingular
public import ANNS.ChapterII.CechBaseSingular

/-!
# Real first Chern class on the support of a divisor

The coefficient change in the ANNS flatness criterion takes values in
complex sheaf cohomology. Its kernel agrees with the real one. The map
to ordinary singular cohomology preserves these classes on any
paracompact Hausdorff support. Only the reverse implication needs a
comparison hypothesis.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.RealClass

open CategoryTheory TopologicalSpace
open ANNS ANNS.ChapterII ANNS.ChapterII.ContinuousAtlas
open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Transition ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X] {ι : Type}

/-- Real part and complexification preserve the image of the integral class. -/
theorem complex_zero_iff_real (c : Cocycle ι X ℂˣ) :
    Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern c) = 0 ↔
      Sheaf.H.map (coefficient X (fromInteger ℝ 1)) 2 (chern c) = 0 := by
  constructor
  · intro h
    have e : coefficient X (fromInteger ℂ 1) ≫
        coefficient X Complex.reAddGroupHom.toIntLinearMap =
        coefficient X (fromInteger ℝ 1) := by
      ext U s
      apply Subtype.ext
      funext x
      change Complex.reAddGroupHom (s.val x • (1 : ℂ)) = s.val x • (1 : ℝ)
      rw [map_zsmul]
      rfl
    rw [← e, Sheaf.H.map_comp_apply, h, map_zero]
  · intro h
    have e : coefficient X (fromInteger ℝ 1) ≫
        coefficient X Complex.ofRealHom.toAddMonoidHom.toIntLinearMap =
        coefficient X (fromInteger ℂ 1) := by
      ext U s
      apply Subtype.ext
      funext x
      change Complex.ofRealHom (s.val x • (1 : ℝ)) = s.val x • (1 : ℂ)
      rw [map_zsmul, map_one]
    rw [← e, Sheaf.H.map_comp_apply, h, map_zero]

/-- The image of the sheaf class is the coefficient change of the
ordinary integral first Chern class. -/
theorem comparison_real (c : Cocycle ι X ℂˣ) :
    SingularEdge.sheafMap X ℝ 2
        (Sheaf.H.map (coefficient X (fromInteger ℝ 1)) 2 (chern c)) =
      Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X)
        (fromInteger ℝ 1) 2 (singularChern c) :=
  SingularEdge.sheafMap_natural (fromInteger ℝ 1) (chern c)

theorem complex_zero_of_singular_of_injective (c : Cocycle ι X ℂˣ)
    (hinj : Function.Injective (SingularEdge.sheafMap X ℝ 2))
    (h : Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X)
      (fromInteger ℝ 1) 2 (singularChern c) = 0) :
    Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern c) = 0 := by
  apply (complex_zero_iff_real c).mpr
  apply hinj
  rw [comparison_real, h, map_zero]

theorem complex_zero_of_singular (c : Cocycle ι X ℂˣ) (hX : LocallyContractibleSpace X)
    (h : Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X)
      (fromInteger ℝ 1) 2 (singularChern c) = 0) :
    Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern c) = 0 :=
  complex_zero_of_singular_of_injective c (SingularEdge.sheafMap_bijective hX ℝ 2).injective h

open OrderedCech.Comparison.BaseMap

/-- A neighborhood retraction suffices for injectivity on the support.
Only the ambient neighborhood needs to be locally contractible. -/
theorem comparison_injective_of_retract {U : TopCat.{0}} [T2Space U] [ParacompactSpace U]
    (i : X ⟶ U) (r : U ⟶ X) (hir : i ≫ r = 𝟙 X) (hU : LocallyContractibleSpace U) :
    Function.Injective (SingularEdge.sheafMap X ℝ 2) := by
  have hleft (z : Hs (GX X ℝ) 2) : pullConstant i ℝ 2 (pullConstant r ℝ 2 z) = z := by
    obtain ⟨a, rfl⟩ := (global_bijective (GX X ℝ) 2).surjective z
    rw [pullConstant_global, pullConstant_global, ← SingularEdge.globalPull_comp, hir,
      SingularEdge.globalPull_id]
  intro x y e
  have hxy : pullConstant r ℝ 2 x = pullConstant r ℝ 2 y := by
    apply (SingularEdge.sheafMap_bijective hU ℝ 2).injective
    rw [sheafMap_pull, sheafMap_pull, e]
  exact (hleft x).symm.trans ((congrArg (pullConstant i ℝ 2) hxy).trans (hleft y))

theorem real_zero_of_flat (c : Cocycle ι X ℂˣ) (hc : c.IsFlat) :
    Sheaf.H.map (coefficient X (fromInteger ℝ 1)) 2 (chern c) = 0 :=
  (complex_zero_iff_real c).mp (flat_killed c hc)

theorem singular_real_zero_of_flat (c : Cocycle ι X ℂˣ) (hc : c.IsFlat) :
    Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X)
      (fromInteger ℝ 1) 2 (singularChern c) = 0 := by
  rw [← comparison_real, real_zero_of_flat c hc, map_zero]

/-- The restricted topological line admits a presentation by locally constant
unitary transitions. The change of presentation is a continuous gauge. -/
def UnitaryOnSupport (c : Cocycle ι X ℂˣ) : Prop :=
  ∃ (κ : Type) (d : Cocycle κ X ℂˣ), GaugeRelated c d ∧ d.IsFlat ∧
    ∀ i j x, x ∈ d.U i → x ∈ d.U j → ‖(d.transition i j x : ℂ)‖ = 1

theorem complex_zero_of_gauge_flat {κ : Type} (c : Cocycle ι X ℂˣ)
    (d : Cocycle κ X ℂˣ) (hcd : GaugeRelated c d) (hd : d.IsFlat) :
    Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern c) = 0 := by
  rw [(chern_eq_iff_gauge c d).mpr hcd, flat_killed d hd]

theorem complex_zero_of_unitary (c : Cocycle ι X ℂˣ) (h : UnitaryOnSupport c) :
    Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern c) = 0 := by
  obtain ⟨_, d, hcd, hd, _⟩ := h
  exact complex_zero_of_gauge_flat c d hcd hd

theorem complex_zero_of_trivial (c : Cocycle ι X ℂˣ)
    (h : GaugeRelated c (productAtlas X).cocycle) :
    Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern c) = 0 :=
  complex_zero_of_gauge_flat c (productAtlas X).cocycle h
    (fun _ _ ↦ IsLocallyConstant.const 1)

end DivisorNeighborhoods.Trace.RealClass
