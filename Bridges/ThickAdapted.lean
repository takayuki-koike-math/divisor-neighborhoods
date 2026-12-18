module

public import Bridges.ThickLift

/-!
# Adapted frames from the generator on qD

The discrepancy is first shown to lie in the actual sheaf ideal of the
closed subspace. Sending this ideal to the analytic germ ring supplies
the exact input for gluing.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocalEquation
open QuotientCoherence (germAt)
open Set Filter TopologicalSpace Ueda Assembly
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

open WeilOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {n : ℕ} (h : A.Pure n) {Y : Set X} {x : X} {D : Weil.Divisor A.object}
    {ι : Type} {W : ι → Set X} {j k : ℕ} {J : DefiningIdeal A.object}

namespace Line

open _root_.DivisorNeighborhoods.Lecture.Line.Frames Flat.CenterGenerator
variable {m q : ℕ}

/-- Projection of an ambient overlap germ in the ANNS quotient. -/
theorem project_transition :
    letI := h.charted
    letI := h.complex ∞
    ∀ (L : Flat.LineCocycle (E := H n) W) (i j : ι) (p : Y)
      (hp : p.val ∈ J.support) (hi : p.val ∈ W i) (hj : p.val ∈ W j),
      project h J ⟨p.val,hp⟩ (transitionUnit Y L i j p hi hj).val =
        (ofLine h L).transition J i j ⟨p.val,hp⟩ hi hj := by
  let := h.charted
  let := h.complex ∞
  intro L i j p hp hi hj
  rw [← transition_germ h Y L i j p hi hj]
  exact project_scalar h (V := (ofLine h L).U i ⊓ (ofLine h L).U j)
    ⟨p.val,hp⟩ ⟨hi,hj⟩ _

theorem adapted_quotient (hY : IsCompact Y) (hJ : Y ⊆ J.support) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (L : Flat.LineCocycle (E := H n) W) (B : Jet.DivisorData (E := H n) Y m)
      (_ : ∀ y : Y, Ideal.map (LocalToJet.equiv h y.val) (J.atPoint y.val) ≤ B.ideal y ^ q)
      (hc : (ofLine h L).Covers J) (s : (ofLine h L).Global J hc),
      Generates s → Nonempty (Adapted L B q) := by
  let := h.charted
  let := h.complex ∞
  intro L B hI hc s hs
  let F := ofLine h L
  let p := fun y : Y => (⟨y.val,hJ y.property⟩ : J.base)
  choose a ha using fun y : Y => hc y.val (hJ y.property)
  have hus := (Frames.generates_iff (F := F) (I := J) (hI := hc) s).mp hs
  choose V hv i f hf hn he using fun y : Y =>
    represent_unit h (J := J) (U := F.U (a y))
      (component (F := F) (hI := hc) s (a y)) (hus (a y)) (p y) (ha y)
  have hcov : Y ⊆ ⋃ y, (V y : Set X) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩
  obtain ⟨active,hac⟩ := hY.elim_finite_subcover (fun y => (V y : Set X))
    (fun y => (V y).isOpen) hcov
  refine ⟨⟨active,a,fun y => V y,fun y => (V y).isOpen,i,hac,f,hf,hn,?_⟩⟩
  intro y z x hx hx'
  apply hI x
  apply (project_zero h (J := J) (p x) _).mp
  rw [map_sub,map_mul,sub_eq_zero]
  have h₁ := project_transition h (J := J) L (a y) (a z) x
    (hJ x.property) (i y hx) (i z hx')
  exact (congrArg₂ (· * ·) h₁ (he z (p x) hx')).trans
    ((component_law (F := F) (I := J) (hI := hc) s (a y) (a z) (p x) (i y hx)
      (i z hx')).symm.trans (he y (p x) hx).symm)

/-- A single generator on the nonreduced space (j+1)D. There is no
fixed reduction and no assumption of a lift to any larger neighborhood. -/
theorem adapted_thick [T2Space X] [SecondCountableTopology X] (hd : Weil.Effective D) (hY : IsCompact (supportOf A D))
    (hc : supportOf A D ⊆ ⋃ i, W i) :
    letI := h.charted
    letI := h.complex ∞
    ∀ (L : Flat.LineCocycle (E := H n) W)
      (B : Jet.DivisorData (E := H n) (supportOf A D) m)
      (_ : ∀ y, B.ideal y = WeilFrames.pointIdeal h (D := D) y.val)
      (s : H0 ((ofLine h L).onThick hd hc j)),
      Generates s → Nonempty (Adapted L B (j+1)) := by
  let := h.charted
  let := h.complex ∞
  intro L B hB s hs
  refine adapted_quotient h (J := thick A D j) (Y := supportOf A D) (q := j+1) hY
    (divisor_support A.manifold hd (Nat.succ_pos j)).ge L B ?_
    ((ofLine h L).covers_thick hd hc j) s hs
  intro y
  rw [hB y,WeilFrames.pointIdeal,thick,power_stalk,Ideal.map_pow]

end Line
end DivisorNeighborhoods.Lecture
