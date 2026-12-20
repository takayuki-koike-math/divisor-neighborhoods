module

public import Bridges.TraceStokesV7

/-!
# The curvature representative in the definition of qω(D)

Represent the normalized curvature of a smooth metric on [D] on the
ambient manifold X. Only finiteness of volume on compact sets is needed.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS.ChapterIII ComplexTangent Kahler Exterior Set MeasureTheory
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

local notation "Box" => ANNS.BoxFormStokes.Model

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [IsManifold 𝓘(ℂ,H n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Kahler.Domain (H n) c (id : X → X))
    (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    {k : Kahler.Background (H n) X}
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)
    {J : Type} {U : J → Set X} {L : DivisorNeighborhoods.Flat.LineCocycle (E := H n) U}
    (cover : ∀ x : X, ∃ i, x ∈ U i)

local notation "modelX" => (N.model (b := LinearEquiv.refl ℂ (H n)) C continuous_id hk hd hv)

/-- The form iΘ_g/(2π) on X, represented in the same calculus as ω. -/
def ambientCurvature (g : Reference L) : (modelX).B :=
  ⟨_,_,_,_,N.closed_curvature C continuous_id cover g⟩

theorem ambientCurvature_eval (g : Reference L) (x : X) :
    (modelX).ev x (ambientCurvature N C hk hd hv cover g) = put (g.curvature cover x) := rfl

theorem ambientCurvature_closed (g : Reference L) :
    (modelX).D.d (ambientCurvature N C hk hd hv cover g) = 0 :=
  Subtype.ext (Forms.Pair.read_d _ (N.closed_curvature C continuous_id cover g).main.dx)

/-- The divisor current paired with the normalized curvature and the
divided power ω^(n−2)/(n−2)! as in the introduction of v7. -/
def qOmega (T : (modelX).B →+ ℝ) (g : Reference L) : ℝ :=
  T (ambientCurvature N C hk hd hv cover g * (modelX).Ω ^ (n-2)) / (n-2).factorial

/-- As in the introduction of v7, a closed divisor current gives the same
number for every smooth Hermitian metric on the divisor line bundle. -/
theorem qOmega_independent (T : (modelX).B →+ ℝ) (hc : ∀ v, T ((modelX).D.d v) = 0)
    (h h' : Reference L) :
    qOmega N C hk hd hv cover T h = qOmega N C hk hd hv cover T h' := by
  obtain ⟨f,hf,he⟩ := metric_ratio cover h h'
  have hr : Regular (H n) (id : X → X) f := fun x => Coordinates.smooth_pull (hf x)
  have hdiff : ambientCurvature N C hk hd hv cover h' =
      ambientCurvature N C hk hd hv cover h - (modelX).D.ddc ((modelX).lift f) := by
    apply (modelX).faithful
    intro x
    rw [map_sub,ambientCurvature_eval,ambientCurvature_eval,(modelX).ddc hr,id_eq,he,map_sub]
  have hz := hc ((modelX).D.dc ((modelX).lift f) * (modelX).Ω ^ (n-2))
  rw [(modelX).D.d_mul,(modelX).d_omega_power,mul_zero,add_zero] at hz
  unfold qOmega
  rw [hdiff,sub_mul,map_sub,Forms.Calculus.ddc,hz,sub_zero]

end DivisorNeighborhoods.Trace
