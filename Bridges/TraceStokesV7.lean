module

public import Bridges.Realization
public import Bridges.EdgeSection
public import Bridges.CenteredBounds
public import Bridges.TraceEqualityV7
public import Bridges.LecturePairings

/-!
# The two integrations in (2.9)

Use the normalized curvature A = iΘ/(2π). Multiply the two equations by
(n−2)! to use the ordinary power of ω in the ANNS exterior algebra. The
current equation (2.8) is an explicit input, tested on compact forms.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open Exterior Forms ANNS ANNS.ChartTangentMaps Set Filter
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 275000

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] [ChartedSpace (BoxFormStokes.Model n) X]
    {c : A → OpenPartialHomeomorph X (BoxFormStokes.Model n)}
    (C : OrientedAtlasIntegral.OrientedCover c)

open ANNS.BoxFormStokes
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {j : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : E ≃ₗ[ℂ] (ι → ℂ)}
    {k : Background E M}

open MeasureTheory

open ANNS.ManifoldExteriorDerivative
namespace Domain

variable (U : Domain E c p) (hp : Continuous p)
    {J : Type} {W : J → Set M} {L : DivisorNeighborhoods.Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) (g : Reference L)

include hp in
theorem closed_curvature :
    ((U.frames C).pair C).Closed (put ∘ g.curvature cover ∘ p) 0 0 0 := by
  apply (U.frames C).closed_two C (a := g.curvature cover ∘ p) (fun x => g.curvature_real cover (p x))
  let a : M → E → Piece E 2 := fun z => coordinate (chartAt E z) (g.curvatureForm cover)
  have hl (x y : M) (h : x ∈ (chartAt E y).source) {i : J} (hi : x ∈ W i) :
      a y (chartAt E y x) = Connection.ddc (localFn E (g.frameWeight i) y) (chartAt E y x) :=
    (g.curvature_near cover y ((chartAt E y).map_source h)
      (i := i) (by rwa [(chartAt E y).left_inv h])).self_of_nhds
  have ha (z : M) : center a z = g.curvature cover z := by
    obtain ⟨i,hi⟩ := cover z
    rw [g.curvature_frame cover hi]
    exact hl z z (mem_chart_source E z) hi
  have he : put ∘ g.curvature cover ∘ p = field p a :=
    funext fun x => congrArg put (ha (p x)).symm
  have hd : (U.frames C).Derivative c (field p a) (put ∘ (fun _ => (0 : Piece E 3))) := by
    apply U.chart_derivative C hp
    · intro x z hz
      obtain ⟨i,hi⟩ := cover (p x)
      rw [ha,g.curvature_frame cover hi,hl (p x) z hz hi]
      exact (g.frameWeight_smooth hi).levi_change hz
    · exact fun x => (g.curvature_smooth_closed cover _
        ((chartAt E (p x)).map_source (mem_chart_source E (p x)))).1
    · exact fun x => (g.curvature_smooth_closed cover _
        ((chartAt E (p x)).map_source (mem_chart_source E (p x)))).2
  rw [he]
  rw [show (put ∘ (fun _ : X => (0 : Piece E 3))) = 0 by funext x; exact map_zero _] at hd
  exact hd

variable [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] {ν : Measure X} [IsFiniteMeasure ν]

theorem realize_curvature (hk : k.IsKahler) (hd : 2 * Fintype.card ι = n+1)
    (hν : U.HasVolume C k ν) :
    let m := U.model (b := b) C hp hk hd hν
    ∃ a : m.B, (∀ x, m.ev x a = put (g.curvature cover (p x))) ∧ m.D.d a = 0 := by
  have h := U.closed_curvature C hp cover g
  exact ⟨⟨_,_,_,_,h⟩,fun _ => rfl,Subtype.ext (Forms.Pair.read_d _ h.main.dx)⟩

end Domain

namespace Model
variable [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℝ,BoxFormStokes.Model n) ∞ X] {ν : Measure X}
    {C : OrientedAtlasIntegral.OrientedCover c} (m : Kahler.Model C p ν k b)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [DecidableEq ι] in
theorem d_omega_power (r : ℕ) : m.D.d (m.Ω ^ r) = 0 := by
  induction r with
  | zero =>
    rw [pow_zero]
    have h := m.D.d_mul 1 1
    rw [one_mul,mul_one,map_one m.D.parity,one_mul] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  | succ r ih => rw [pow_succ,m.D.d_mul,ih,m.d_closed,zero_mul,mul_zero,zero_add]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [DecidableEq ι] in
/-- Test (2.8) on A ∧ ω^(n−2), then use the ANNS compact Stokes
theorem with primitive dᶜu ∧ A ∧ ω^(n−2). Only the test form needs
compact support. TD is integration on the divisor, t is the current
of the locally integrable logarithm. -/
theorem curvature_pairings (a : m.B) (ha : m.D.d a = 0)
    {K : Set X} (hk : IsCompact K) (hs : ∀ x ∉ K, m.ev x a = 0)
    (TD t : m.B →+ ℝ)
    (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (a * v) = t (m.D.ddc v)) :
    let v := a * m.Ω ^ (Fintype.card ι - 2)
    IsCompact (m.rep.support v) ∧ m.rep.functional (a * v) = TD v ∧
      ∀ u : M → ℝ, m.rep.functional (m.D.ddc (m.lift u) * v) = 0 := by
  let v := a * m.Ω ^ (Fintype.card ι - 2)
  have hK := m.compact_of_vanish hk v (fun x hx => by unfold v; rw [map_mul,hs x hx,zero_mul])
  have hv : m.D.d v = 0 := by
    unfold v
    rw [m.D.d_mul,ha,m.d_omega_power,zero_mul,mul_zero,zero_add]
  have hdd : m.D.ddc v = 0 := by
    have h := m.D.anti v
    rw [hv,map_zero,eq_neg_iff_add_eq_zero,zero_add] at h
    exact h
  refine ⟨hK,?_,fun u => ?_⟩
  · have h := pl v hK
    rw [hdd,map_zero] at h
    exact (sub_eq_zero.mp h).symm
  · have h := m.rep.integration.stokes
      (m.rep.integration.mul_left (m.D.dc (m.lift u)) (b := v) hK)
    rw [m.D.d_mul,hv,mul_zero,add_zero] at h
    exact h

end Model
end DivisorNeighborhoods.Kahler

namespace DivisorNeighborhoods.Trace
open Kahler Exterior Set ANNS.ChapterIII ComplexTangent ComplexGeometry
open scoped Topology ContDiff Manifold InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n r : ℕ} {X Z : Type} [TopologicalSpace X] [ChartedSpace (H n) X]
    [TopologicalSpace Z] [MeasurableSpace Z] [T2Space Z] [SigmaCompactSpace Z]
    [ChartedSpace (ANNS.BoxFormStokes.Model r) Z]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model r) ∞ Z]
    {I : Type} {c : I → OpenPartialHomeomorph Z (ANNS.BoxFormStokes.Model r)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : Z → X} {ν : MeasureTheory.Measure Z} {k : Background (H n) X}
    {b : H n ≃ₗ[ℂ] (Fin n → ℂ)} (m : Kahler.Model C p ν k b)
    {E F D ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [AddCommGroup D] [Module ℝ D] [Fintype ι]
    {W : ι → E →ₗ[ℝ] E} (M : HessianPartition D W)
    (J : Submodule ℝ (X → Piece (H n) 2)) (d : J →ₗ[ℝ] D)
    (T : E →ₗ[ℝ] F)

open Lecture MeasureTheory
variable [OpensMeasurableSpace Z] [IsFiniteMeasure ν]

/-- The polarization of the matrix expression in (2.2), relative
to the Kähler metric. -/
def traceIntegrand (k : Background (H n) X) (b : H n ≃ₗ[ℂ] (Fin n → ℂ))
    (α β : X → Piece (H n) 2) (x : X) : ℝ :=
  let G := covariant (Kahler.omega (k.frame b x))
  (traceProduct (G⁻¹ * covariant (β x)) (G⁻¹ * covariant (α x))).re

/-- Recover the normalized integral in (2.9) from the matrix
trace formula in the ANNS coframe. -/
theorem wedge_integral (hn : 2 ≤ n) (α β : X → Piece (H n) 2)
    (hα : ∀ x, Real11 (α x)) (hβ : ∀ x, Real11 (β x))
    (A B : m.B) (ha : ∀ x, m.ev x A = put (α (p x)))
    (hb : ∀ x, m.ev x B = put (β (p x)))
    (hk : IsCompact (m.rep.support (A * m.Ω ^ (n-2)))) :
    m.rep.functional (B * (A * m.Ω ^ (n-2))) / (n-2).factorial =
      ∫ x, traceIntegrand k b α β (p x) ∂ν := by
  have hr : Regular (H n) p (fun _ => 0) := fun _ => contDiffAt_const
  have he (x : Z) :
      m.coeff (B * (A * m.Ω ^ (n-2))) x =
        (↑(n-2).factorial : ℝ) * traceIntegrand k b α β (p x) := by
    have hw : m.ev x (m.Ω ^ (n-2)) = put (Kahler.omega (k.frame b (p x))) ^ (n-2) := by
      rw [map_pow,m.omega_eval]
    have H := Lecture.read_mixed (m.reading hr x) hn
      (M := B) (N := A) (W := m.Ω ^ (n-2)) (hb x) (hβ _) (ha x) (hα _) hw
    change m.coeff _ _ = _ at H
    rw [H]
    simp [mixedDensity,traceIntegrand,Complex.mul_re]
  rw [m.integral _ (m.rep.integration.mul_left B (b := A * m.Ω ^ (n-2)) hk)]
  change (∫ x, m.coeff (B * (A * m.Ω ^ (n-2))) x ∂ν) / _ = _
  simp_rw [he]
  rw [integral_const_mul,mul_div_cancel_left₀ _ (by positivity)]

/-- Both inputs of theorem_1_1_v7 that refer to (2.9).
Here pairing is the L² interpretation of the matrix trace formula
for the compact curvature against a represented real (1,1)-form.
The value of q is the divisor pairing with the normalized curvature
and the divided power Bω. -/
theorem equation_2_9 (hn : 2 ≤ n) (α : X → Piece (H n) 2) (hα : α ∈ J)
    (hreal : ∀ x, Real11 (α x)) (a : E) (ha : M.into a = d ⟨α,hα⟩)
    (A : m.B) (hv : ∀ x, m.ev x A = put (α (p x))) (hd : m.D.d A = 0)
    {K : Set Z} (hk : IsCompact K) (hs : ∀ x ∉ K, α (p x) = 0)
    (TD t : m.B →+ ℝ)
    (pl : ∀ v, IsCompact (m.rep.support v) →
      TD v - m.rep.functional (A * v) = t (m.D.ddc v))
    (pairing : ∀ (β : J) (z : E), M.into z = d β → (∀ x, Real11 (β.val x)) →
      mixed T a z = ∫ x, traceIntegrand k b α β.val (p x) ∂ν) :
    let q := TD (A * m.Ω ^ (n-2)) / (n-2).factorial
    square T ((2 * Real.pi) • a) = (2 * Real.pi) ^ 2 * q ∧
      ∀ u : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u →
        ∀ (hu : levi (H n) u ∈ J) (z : E), M.into z = d ⟨levi (H n) u,hu⟩ →
          mixed T ((2 * Real.pi) • a) z = 0 := by
  have h := m.curvature_pairings A hd hk
    (fun x hx => by rw [hv,hs x hx,map_zero]) TD t pl
  simp only [Fintype.card_fin] at h
  obtain ⟨hK,h₁,h₂⟩ := h
  constructor
  · have e := (pairing ⟨α,hα⟩ a ha hreal).trans
      (wedge_integral m hn α α hreal hreal A A hv hv hK).symm
    rw [h₁] at e
    simp only [mixed,real_inner_self_eq_norm_sq] at e
    rw [square,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,← mul_sub,e]
  · intro u hu hj z hz
    have hr : Regular (H n) p u := fun x => Coordinates.smooth_pull (hu (p x))
    have hβ (x : X) : Real11 (levi (H n) u x) :=
      SmoothAt.real (show SmoothAt (H n) u x from Coordinates.smooth_pull (hu x))
    have e := (pairing ⟨levi (H n) u,hj⟩ z hz hβ).trans
      (wedge_integral m hn α _ hreal hβ A _ hv (m.ddc hr) hK).symm
    rw [h₂,zero_div,mixed] at e
    rw [mixed,map_smul,real_inner_smul_left,real_inner_smul_left,← mul_sub,e,mul_zero]

end DivisorNeighborhoods.Trace
