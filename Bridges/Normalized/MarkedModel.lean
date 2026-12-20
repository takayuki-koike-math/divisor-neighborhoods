module

public import Bridges.Normalized.SuspensionTube
public import ANNSUeda.Suspension.DefiningLinear

/-!
# The fixed-parameter suspension of §3 in the coordinates of ANNS IV.7

Use the additive periods 1 and i, with the positive second generator
acting by the quadratic polynomial of v7. This is the fixed surface.
The identification with the fiber of a threefold is a separate step.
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

namespace MarkedFiber
open ANNS.AlgebraicTopology

/-- The germ used for both the holonomy calculation and the type criterion. -/
theorem representative (z : Circle) :
    ∃ h : ANNS.ChapterIV.Suspension.Germ, (h.e : ℂ → ℂ) = holonomy z := by
  refine ANNS.ChapterIV.Suspension.Germ.represents ?_ (holonomy_zero z)
    ((holonomy_multiplier z).deriv.trans_ne z.coe_ne_zero)
  unfold holonomy
  exact (analyticAt_const.mul analyticAt_id).add (analyticAt_id.pow 2)

/-- The square suspension in the additive convention of the paper. -/
def model (z : Circle) : Data := ⟨Complex.I,by simp,(representative z).choose⟩

theorem periods (z : Circle) : (model z).τ = Complex.I := rfl

theorem fiber (z : Circle) : ((model z).f : ℂ → ℂ) = holonomy z :=
  (representative z).choose_spec

theorem multiplier (z : Circle) : (model z).μ = (z : ℂ) := by
  change deriv (model z).f 0 = _
  rw [fiber,(holonomy_multiplier z).deriv]

theorem unit (z : Circle) : ‖(model z).μ‖ = 1 := by
  simp [multiplier]

/-- Check the orientation of both fundamental loops. -/
theorem generators (z : Circle) :
    (model z).marking (loopClass (model z).first) = .ofAdd (1,0) ∧
    (model z).marking (loopClass (model z).second) = .ofAdd (0,1) ∧
    (model z).Holonomy (model z).first id ∧
    (model z).Holonomy (model z).second (holonomy z) := by
  simpa only [fiber] using (model z).holonomy_generators

theorem normal_power (z : Circle) (k : ℕ) :
    NormalPower (model z).smooth (model z).compact k ↔ z ^ k = 1 := by
  rw [(model z).power_iff (unit z),multiplier]
  exact ⟨fun h => Subtype.ext (by simpa using h),fun h => by
    simpa using congrArg (fun y : Circle => (y : ℂ)) h⟩

theorem normal_torsion (z : Circle) :
    (∃ k : ℕ, 0 < k ∧ NormalPower (model z).smooth (model z).compact k) ↔
      TorsionNormal z := by
  simp only [normal_power,torsionNormal_iff,RootParameter]

/-- In Lemma 3.1 the degree calculation supplies nonperiodicity.
Use the finite-type direction of Koike–Ogawa in ANNS. -/
theorem finite_model (z : Circle) (hz : RootParameter z) :
    ∃! m, FiniteType (model z).center m := by
  obtain ⟨m,hm,hz⟩ := hz
  apply (model z).finite_type_of_iterate hm
  · rw [multiplier]
    simpa using congrArg (fun y : Circle => (y : ℂ)) hz
  · rw [fiber]
    exact iterate_ne_id_germ z m hm

/-- The implication needed in the last paragraph of §3.
The input conjugacy need only have nonzero derivative. -/
theorem linear_system (z : Circle) (h : Linearizable z) :
    ∃ (J : Type) (Ω : Set (model z).Surface) (S : System (model z).center J Ω),
      ∀ i j x, x ∈ S.domain i ∩ S.domain j →
        S.transition i j x * S.coord j x = S.coord i x := by
  obtain ⟨g,hg,h₀,h₁,hc⟩ := h
  obtain ⟨b,hb⟩ := ANNS.ChapterIV.Suspension.Germ.represents hg h₀ h₁
  have hl : (model z).LinLaw b := by
    unfold Data.LinLaw
    rw [hb,fiber,multiplier]
    exact hc
  exact ⟨ℂ,_,(model z).exactSystem b hl (unit z),
    fun i j x hx => ((model z).exact_linear b hl (unit z) i j x hx).symm⟩

end MarkedFiber
end DivisorNeighborhoods.Gamma
