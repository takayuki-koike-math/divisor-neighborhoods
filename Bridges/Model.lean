module

public import Bridges.Background
public import Bridges.Stokes

/-!
# A level-independent realization of smooth forms on the punctured set

The geometry supplies a calculus, its ANNS Stokes realization, evaluation
in the point charts and an integral in the volume normalization. It does
not depend on the potential, metric, order, partition, cutoff, or level.
The first and second derivatives below are the actual Fréchet and exterior
derivatives. All products of them are handled by ring homomorphisms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Coefficients Forms Transfer Filter Set MeasureTheory Gluing
open Bundle ANNS.HermitianMetric
open scoped Manifold Topology ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {E M X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model n) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {A : Type} {c : A → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model n)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : X → M} {ν : Measure X} {k : Background E M} {b : E ≃ₗ[ℂ] (ι → ℂ)}

/-- Only smoothness along the punctured domain matters. Values assigned
to a function on the divisor play no role. -/
def Regular (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (p : X → M) (f : M → ℝ) := ∀ x, SmoothAt E f (p x)

/-- The remaining realization of global forms and their integrals.
The only normalized coefficient is the volume itself. The fixed reference
coordinates b are used to index the complex dimension. -/
structure Model (C : ANNS.OrientedAtlasIntegral.OrientedCover c)
    (p : X → M) (ν : Measure X) (k : Background E M) (b : E ≃ₗ[ℂ] (ι → ℂ)) where
  B : Type
  [ringB : Ring B]
  D : Calculus B
  rep : Atlas.Representation D C
  ev : X → B →+* Total E
  faithful : ∀ {a d}, (∀ x, ev x a = ev x d) → a = d
  supp : ∀ a, rep.support a = closure {x | ev x a ≠ 0}
  lift : (M → ℝ) → B
  even : ∀ {f}, Regular E p f → D.parity (lift f) = lift f
  value : ∀ {f}, Regular E p f → ∀ x, ev x (lift f) = put (scalar (f (p x) : ℂ))
  d : ∀ {f}, Regular E p f → ∀ x, ev x (D.d (lift f)) = put (first (diff E f (p x)))
  dc : ∀ {f}, Regular E p f → ∀ x, ev x (D.dc (lift f)) = put (conjugateDiff (diff E f (p x)))
  ddc : ∀ {f}, Regular E p f → ∀ x, ev x (D.ddc (lift f)) = put (levi E f (p x))
  Ω : B
  kahler : ∀ x, ev x Ω = put (k.coeff (p x) (p x))
  d_closed : D.d Ω = 0
  dc_closed : D.dc Ω = 0
  top : X → Total E →ₗ[ℂ] ℂ
  normal : ∀ x, top x (divided (ev x Ω) (Fintype.card ι)) = 1
  continuous : ∀ a, Continuous (fun x => (top x (ev x a)).re)
  integral : ∀ a, IsCompact (rep.support a) →
    rep.functional a = ∫ x, (top x (ev x a)).re ∂ν

namespace Model
attribute [instance] Model.ringB

variable (m : Model C p ν k b) {f : M → ℝ}

def coeff (a : m.B) (x : X) := (m.top x (m.ev x a)).re

theorem omega_eval (x : X) : m.ev x m.Ω = put (omega (k.frame b (p x))) := by
  rw [Background.frame_spec, m.kahler]

omit [DecidableEq ι] in
theorem lift_mul (hf : Regular E p f) (a : m.B) (x : X) :
    m.coeff (m.lift f * a) x = f (p x) * m.coeff a x := by
  rw [coeff,coeff,map_mul,m.value hf,put_scalar,← Algebra.smul_def,map_smul,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]

omit [DecidableEq ι] in
theorem lift_comm (hf : Regular E p f) (a : m.B) : a * m.lift f = m.lift f * a := by
  apply m.faithful
  intro x
  rw [map_mul,map_mul,m.value hf,put_scalar,Algebra.commutes]

omit [DecidableEq ι] in
theorem compact_of_vanish {S : Set X} (hs : IsCompact S) (a : m.B)
    (ha : ∀ x ∉ S, m.ev x a = 0) : IsCompact (m.rep.support a) := by
  apply hs.of_isClosed_subset (m.rep.closed _)
  rw [m.supp]
  exact closure_minimal (fun x hx => by by_contra h; exact hx (ha x h)) hs.isClosed

omit [DecidableEq ι] in
theorem support_coeff (a : m.B) : tsupport (m.coeff a) ⊆ m.rep.support a := by
  rw [m.supp]
  apply closure_mono
  intro x hx
  show m.ev x a ≠ 0
  intro hz
  apply hx
  rw [coeff,hz,map_zero,Complex.zero_re]

variable [OpensMeasurableSpace X] [IsFiniteMeasure ν]

/-- The support and regularity of a global form imply integrability of
its top coefficient whenever the form is compactly supported. -/
def volume (hf : Regular E p f) :
    Transfer.Volume m.rep.integration ν (f ∘ p) where
  coeff := m.coeff
  V := m.lift f
  even := m.even hf
  times := m.lift_mul hf
  dc_compact {_a} ha := IsCompact.of_isClosed_subset ha (m.rep.closed _) (m.rep.dcsupp _)
  integrable {a} ha := (m.continuous a).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset ha (isClosed_tsupport _) (m.support_coeff a))
  represents {a} ha := m.integral a ha

def reading (hf : Regular E p f) (x : X) :
    Reading (m.volume hf) x (k.frame b (p x)) where
  ev := m.ev x
  top := m.top x
  normal := by rw [vol,← m.omega_eval]; exact m.normal x
  represents _ := rfl

end Model
end DivisorNeighborhoods.Kahler
