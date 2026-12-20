module

public import Bridges.TraceSurfaceCompareV7
public import Bridges.TraceSurfaceTransferV7

/-!
# The degree of Theorem 1.1 is the classical self-intersection on a surface
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Surface
open ANNS.ChapterIII ComplexTangent ComplexGeometry MeasureTheory TopologicalSpace Set
open Exterior Kahler AnalyticGeometry DivisorMetric
open HolBundle HolBundle.Presentation Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR.Pairing HodgeVolume Bidegree.WithFrame
open scoped TensorProduct Topology Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5400

variable {X : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {A : ComplexGeometry.Atlas X} (a : A.Pure 2) (D : Intersection.Cycle A.object)
    (F : Lecture.WeilFrames A D.val)

local notation "Box" => ANNS.BoxFormStokes.Model
variable [ChartedSpace (Box 3) X] [IsManifold 𝓘(ℝ,Box 3) ∞ X]
    {μ : Measure X} {I : Type} {c : I → OpenPartialHomeomorph X (Box 3)}
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c) [IsFiniteMeasureOnCompacts μ]
    {Ω : Opens X} (hne : Nonempty Ω) [SigmaCompactSpace Ω]

attribute [local instance] OnOpen.complexCharts OnOpen.complexStructure

/-- Compare the functional in the proof of Theorem 1.1 with the integer
defined by the degrees of the divisor line on the normalized curves. -/
theorem qOmega_selfIntersection (hi : Lecture.supportOf A D.val ⊆ Ω) :
    letI := a.charted
    letI := a.complex ∞
    ∀ {k : Kahler.Background (H 2) X} (N : Kahler.Domain (H 2) c (id : X → X))
      (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin 2) = 3+1) (hv : N.HasVolume C k μ),
    let mX := N.model (b := LinearEquiv.refl ℂ (H 2)) C continuous_id hk hd hv
    ∀ {κ : Kahler.Form (H 2) Ω} (m : Kahler.Model (OnOpen.oriented hne C) (id : Ω → Ω)
      (μ.comap (Subtype.val : Ω → X)) κ.toBackground (LinearEquiv.refl ℂ (H 2))),
    Tensor.Restriction k κ →
    ∀ (g : Reference (OnOpen.restrictLine Ω (F.frames.bundle a))) (TD t : m.B →+ ℝ) (u : m.B),
    (∀ x, m.ev x u = put (g.curvature (OnOpen.restrictCover Ω F.cover) x)) →
    m.D.d u = 0 → (∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (u * v) = t (m.D.ddc v)) →
    ∀ (TX : mX.B →+ ℝ), DivisorPush N C hk hd hv hne m (Lecture.supportOf A D.val) TD TX →
    (∀ v, TX (mX.D.d v) = 0) → ∀ h : Reference (F.frames.bundle a),
    qOmega N C hk hd hv F.cover TX h = (selfIntersection a D : ℝ) := by
  let := a.charted
  let := a.complex ∞
  intro k N hk hd hv mX κ m hω g TD t u he ha pl TX hp hc h
  obtain ⟨d,hda,K,hK,hsub,hout⟩ := adapted_inside a F D.compact Ω hi
  let h' := reference a F d
  let w := ambientCurvature N C hk hd hv F.cover h'
  have hw (x : X) : mX.ev x w = put (h'.curvature F.cover x) := rfl
  have hcw : IsCompact (mX.rep.support w) :=
    mX.compact_of_vanish hK w fun x hx => by rw [hw,hout x hx,map_zero]
  let : LocallyCompactSpace X := A.locallyCompact
  let G := Tangent.Hermitian.choose a
  refine (qOmega_independent N C hk hd hv F.cover TX hc h h').trans ?_
  refine (qOmega_adapted N C hk hd hv hne m F.cover hω g TD t u he ha pl TX hp
    h' hK hsub hout).trans ?_
  exact (square_integral a F d G hda N hk hv mX w hw hcw).symm.trans
    (chern_square a D d G hda)

end DivisorNeighborhoods.Trace.Surface
