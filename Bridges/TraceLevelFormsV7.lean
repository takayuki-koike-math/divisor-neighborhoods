module

public import Bridges.TraceDerivativeChartsV7
public import Bridges.TraceRealFaceV7
public import Bridges.TraceOrientedLevelV7

/-!
# Reading the two Stokes primitives of Lemma 2.3

In the real charts with marked coordinate t − ρ, the outward face
coefficient is the top coefficient after wedging with dρ. The
conjugate primitive uses the complex structure and the normalization
of dᶜ in the ambient Kähler calculus.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace
open ANNS ANNS.BoxFormStokes ANNS.OrientedAtlasIntegral ANNS.ManifoldExteriorDerivative
open Kahler Exterior Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

local notation "Box" => ANNS.BoxFormStokes.Model

open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Kahler.Boundary
namespace Tensor

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [ChartedSpace (Box r) X] [IsManifold 𝓘(ℝ,Box r) ∞ X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Type} {c : I → OpenPartialHomeomorph X (Box r)}
    (N : Domain (H n) c (id : X → X)) (C : OrientedCover c)
    {k : Background (H n) X}
    (hk : k.IsKahler) (hd : 2 * Fintype.card (Fin n) = r+1) (hv : N.HasVolume C k μ)
    {U : Set X} (P : SteinPotential n U) (l : ℕ)

namespace OrientedLevel
variable {P l} (A : OrientedLevel r μ k P l)

local notation "coframe" => coframes k (LinearEquiv.refl ℂ (H n)) (id : X → X)

omit [IsFiniteMeasureOnCompacts μ] [BorelSpace X] [IsManifold 𝓘(ℝ,Box r) ∞ X] in
include hd in
theorem coefficient (a : X → Total (H n)) (j : A.atlas.J)
    {y : Box r} (hy : y ∈ (A.atlas.d j).target) :
    let x := (A.atlas.d j).symm y
    topIn id A.atlas.d a j y = (N.frames C).top coframe x (a x) * A.atlas.v j y := by
  let V := A.domain
  let D := A.atlas.cover
  let x := (A.atlas.d j).symm y
  have h := (V.frames D).coord_spec D coframe hd j hy a
  rw [reference_eq,Fintype.card_fin,V.coefficient_eq D _ j hy,
    V.coefficient_eq D _ j hy] at h
  rw [A.density]
  exact h.trans (congrArg (fun z => z * topIn id A.atlas.d (volumeField k id n) j y)
    (readTop_eq (coframe x) ((V.frames D).pointBasis x) ((N.frames C).pointBasis x) hd (a x)))

omit [IsFiniteMeasureOnCompacts μ] [BorelSpace X] [IsManifold 𝓘(ℝ,Box r) ∞ X] in
include hd in
theorem density_real (j : A.atlas.J) {y : Box r} (hy : y ∈ (A.atlas.d j).target) :
    (A.atlas.v j y).im = 0 := by
  have h := (A.domain.frames A.atlas.cover).reference_real A.atlas.cover coframe hd j hy
  rw [reference_eq,Fintype.card_fin,A.domain.coefficient_eq A.atlas.cover _ j hy] at h
  rw [A.density]
  exact h

omit [IsFiniteMeasureOnCompacts μ] [BorelSpace X] [IsManifold 𝓘(ℝ,Box r) ∞ X] in
include hd in
theorem reads {a t : X → Total (H n)}
    (ha : (N.frames C).Derivative c a t) :
    A.atlas.Reads (fun x => ((N.frames C).top coframe x (t x)).re)
      (fun x : frontier (P.sublevel l) =>
        ((N.frames C).top coframe x.val (P.normal l x * a x.val)).re) := by
  let V := A.domain
  let D := A.atlas.cover
  let L := V.frames D
  let η := L.component r a
  have he := Faces.derivative_change N C V D ha
  have hs (j : A.atlas.J) : ContDiffOn ℝ ∞ (coordinate (A.atlas.d j) η)
      (A.atlas.d j).target := L.smooth_part he r j
  refine ⟨Faces.realSection η,fun j => Faces.smooth_real _ (hs j),?_,?_⟩
  · intro j y hy _
    have ht : derivativeCoefficients A.atlas.d η j y = topIn id A.atlas.d t j y := by
      rw [← V.coefficient_eq D _ j hy]
      change extDeriv (coordinate (A.atlas.d j) (L.component r a)) y (frame r) =
        part (r+1) (L.coord (A.atlas.d j) t y) (frame r)
      rw [L.component_chart,(he j y hy).degree]
    rw [Faces.real_derivative j (hs j) hy,ht,A.coefficient N C hd t j hy]
    have hr := A.density_real hd j hy
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
  · intro j i hi y hy hyi
    let x := (A.atlas.d j).symm y
    have hρ : Regular (H n) (id : X → X) (capped P l) :=
      fun z => Coordinates.smooth_pull (capped_smooth P l z)
    have hval := marked_value (p := id) (u := capped P l) A.atlas.marked hi hy
    rw [id_eq,hyi,sub_zero] at hval
    have hx : x ∈ frontier (P.sublevel l) := capped_frontier P l hval
    have hf : face (A.atlas.d j) η i y =
        (topIn id A.atlas.d (differential (E := H n) id (capped P l) * a) j y).re :=
      wedge_face V D continuous_id hρ A.atlas.marked hi hy a
    have hr : face (A.atlas.d j) (Faces.realSection η) i y = face (A.atlas.d j) η i y :=
      Faces.real_boundary _ η i y
    rw [hr,hf,A.coefficient N C hd _ j hy,Complex.mul_re,A.density_real hd j hy,
      mul_zero,sub_zero,Pi.mul_apply,Faces.extend,dite_eq_left hx]
    rw [show differential (E := H n) id (capped P l) x = P.normal l ⟨x,hx⟩ from
      capped_normal P l ⟨x,hx⟩,mul_comm]

end OrientedLevel

local notation "coframe" => coframes k (LinearEquiv.refl ℂ (H n)) (id : X → X)

/-- Evaluate the conjugate primitive in the same orientation as the
ordinary one. The factor is the inverse of the 4π in the definition of dᶜ. -/
def conjugateFace (x : frontier (P.sublevel l)) : Total (H n) →+ ℝ where
  toFun w := ((N.frames C).top coframe x.val
    (P.normal l x * (scale⁻¹ • pull (Connection.J (H n)) w))).re
  map_zero' := by rw [map_zero,smul_zero,mul_zero,map_zero,Complex.zero_re]
  map_add' a b := by
    let : Ring (Total (H n)) := inferInstance
    rw [map_add,smul_add,mul_add,map_add,Complex.add_re]

omit [IsFiniteMeasureOnCompacts μ] [BorelSpace X] [MeasurableSpace X] [T2Space X]
    [SigmaCompactSpace X] [IsManifold 𝓘(ℝ,Box r) ∞ X] [IsManifold 𝓘(ℂ,H n) ∞ X] in
include hd in
theorem top_turn (x : X) (a : X → Total (H n)) :
    (N.frames C).top coframe x (turn X (H n) a x) = (N.frames C).top coframe x (a x) := by
  let e := (N.frames C).pointBasis x
  change part (r+1) (pull (Connection.J (H n)) (a x)) e / _ =
    part (r+1) (a x) e / _
  rw [top_J (coframe x) e hd (frame_real (LinearEquiv.refl ℂ (H n)) x)]

/-- Both coordinate witnesses in Lemma 2.3 come from the ambient model.
The same adapted atlas and the same volume density work for every form. -/
theorem level_charts :
    Nonempty (LevelCharts (N.model (b := LinearEquiv.refl ℂ (H n))
      C continuous_id hk hd hv) P l) := by
  obtain ⟨A⟩ := oriented_level N C hk hd hv P l
  let L := N.frames C
  let R := L.pair C
  refine ⟨⟨A.atlas,conjugateFace N C (k := k) P l,?_,?_⟩⟩
  · intro w
    exact A.reads N C hd (a := w.val) (t := (R.calculus.d w).val) (R.d_spec w)
  · intro w
    let a := (R.calculus.dc w).val
    have h : L.Derivative c (turn X (H n) w.val) (scale • turn X (H n) a) :=
      R.c_spec w
    have h' := L.smul h scale⁻¹
    rw [inv_smul_smul₀ scale_ne] at h'
    have he := A.reads N C hd h'
    have ht : (fun x => (L.top coframe x (turn X (H n) a x)).re) =
        (fun x => (L.top coframe x (a x)).re) :=
      funext fun x => congrArg Complex.re (top_turn N C (k := k) hd x a)
    rw [ht] at he
    exact he
end Tensor
end DivisorNeighborhoods.Trace
