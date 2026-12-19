module

public import Bridges.TraceBoundaryProofV7

/-!
# The two Hessian integrals on a regular sublevel
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Trace.Tensor
open ANNS.ChapterIII ComplexTangent ComplexGeometry ANNS.ScalarExteriorProduct
open Exterior Kahler Lecture MeasureTheory Set Filter Bidegree OneOne
open scoped Manifold Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ}

open Coefficients Forms

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [ChartedSpace (H n) X] [IsManifold 𝓘(ℂ,H n) ∞ X] [SigmaCompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {r : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model r) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ X]
    {I : Type} {c : I → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {k : Kahler.Background (H n) X}
    (m : Kahler.Model C (id : X → X) μ k (LinearEquiv.refl ℂ (H n)))

variable {S : Set X}

/-- In the notation of Lemma 2.3 we keep ω^(n−2) undivided and
include 1/(n−2)! in the integral, also for the boundary term. -/
def bulk (hk : IsCompact (closure S)) : m.B →+ ℝ where
  toFun a := (∫ x in S, m.coeff a x ∂μ) / (n-2).factorial
  map_zero' := by simp [Kahler.Model.coeff]
  map_add' a b := by
    have hi (w : m.B) : IntegrableOn (m.coeff w) S μ :=
      ((m.continuous w).continuousOn.integrableOn_compact hk).mono_set subset_closure
    have he : m.coeff (a+b) = fun x => m.coeff a x + m.coeff b x := by
      ext x
      simp only [Kahler.Model.coeff,map_add,Complex.add_re]
    rw [he,integral_add (hi a) (hi b),add_div]

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
theorem bulk_apply (hk : IsCompact (closure S)) (a : m.B) :
    bulk m hk a = ∫ x in S, m.coeff a x / (n-2).factorial ∂μ :=
  (integral_div _ _).symm

def squareForm (u : X → ℝ) : m.B :=
  m.D.ddc (m.lift u) * (m.D.ddc (m.lift u) * m.Ω ^ (n-2))

omit [IsManifold 𝓘(ℂ,H n) ∞ X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem square_coefficient (hn : 2 ≤ n) {u : X → ℝ}
    (hu : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u) (x : X) :
    m.coeff (squareForm m u) x / (n-2).factorial =
      traceIntegrand k (LinearEquiv.refl ℂ (H n)) (levi (H n) u) (levi (H n) u) x := by
  have hr : Regular (H n) (id : X → X) u := fun x => Coordinates.smooth_pull (hu x)
  have h := mixed_covariant hn (covariant_pos (k.pos x)) (hr x).real (hr x).real
  let b := k.frame (LinearEquiv.refl ℂ (H n)) x
  have he : Kahler.omega b = k.coeff x x := k.frame_spec _ _
  have hv := volume_covariant b
  rw [he] at hv
  rw [covariant_realize (k.pos x).toReal11,hv,vol,Fintype.card_fin,he,id_eq] at h
  have hv' := m.normal x
  rw [Fintype.card_fin,m.kahler,id_eq] at hv'
  rw [squareForm,Kahler.Model.coeff,map_mul (m.ev x),map_mul (m.ev x),map_pow,m.kahler,m.ddc hr,id_eq,
    h,map_smul,hv',smul_eq_mul,mul_one]
  simp only [traceIntegrand,Background.frame_spec,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero]
  rw [mul_div_cancel_left₀ _ (by positivity)]

variable {Ω : TopologicalSpace.Opens X} [ChartedSpace (H n) Ω]
    [IsManifold 𝓘(ℂ,H n) ∞ Ω] {κ : Kahler.Form (H n) Ω}

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] [IsManifold 𝓘(ℂ,H n) ∞ X]
    [SigmaCompactSpace X] in
theorem Restriction.density_eq (hω : Restriction k κ) (hn : 2 ≤ n)
    {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u) {x : X} (hx : x ∈ Ω) :
    density κ (u ∘ (Subtype.val : Ω → X)) x =
      traceIntegrand k (LinearEquiv.refl ℂ (H n)) (levi (H n) u) (levi (H n) u) x := by
  obtain ⟨hs,he⟩ := hω.restrict_levi hu
  let y : Ω := ⟨x,hx⟩
  have hv := (show SmoothAt (H n) (u ∘ Subtype.val) y from Coordinates.smooth_pull (hs y)).real
  have hw := (show SmoothAt (H n) u x from Coordinates.smooth_pull (hu x)).real
  rw [density,extendScalar,dite_eq_left hx]
  simp only [traceIntegrand,Background.frame_spec]
  exact congrArg Complex.re (mixed_change hn (κ.toBackground.pos y) (k.pos x)
    hv hw hv hw (hω.metric y) (he y) (he y))

omit [IsManifold 𝓘(ℂ,H n) ∞ X] in
theorem quadratic_integrals (hn : 2 ≤ n) (hω : Restriction k κ)
    (ho : IsOpen S) (hk : IsCompact (closure S)) (hi : S ⊆ Ω)
    {u φ : X → ℝ} (hu : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u)
    (hφ : ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ φ) :
    (∫ x in S, density κ (u ∘ Subtype.val) x ∂μ) = bulk m hk (squareForm m u) ∧
    (∫ x in S, φ x * density κ (u ∘ Subtype.val) x ∂μ) =
      bulk m hk (m.lift φ * squareForm m u) := by
  have hr : Regular (H n) (id : X → X) φ := fun x => Coordinates.smooth_pull (hφ x)
  rw [bulk_apply,bulk_apply]
  constructor
  · apply setIntegral_congr_fun ho.measurableSet
    exact fun x hx => (hω.density_eq hn hu (hi hx)).trans (square_coefficient m hn hu x).symm
  · apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    dsimp only
    rw [m.lift_mul hr,id_eq,mul_div_assoc,square_coefficient m hn hu,hω.density_eq hn hu (hi hx)]

end DivisorNeighborhoods.Trace.Tensor
