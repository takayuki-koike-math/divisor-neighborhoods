module

public import Bridges.Supports

/-!
# The level data in the three integrations by parts

All three forms use the *same* logarithmic potential and the same two
powers of the background form. Compactness is proved for the products
appearing in Stokes' formula.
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
    [TopologicalSpace M] [ChartedSpace E M] [Fintype ι]
    [TopologicalSpace X] [MeasurableSpace X]
    {n : ℕ} [ChartedSpace (ANNS.BoxFormStokes.Model n) X]
    [IsManifold 𝓘(ℝ, ANNS.BoxFormStokes.Model n) ∞ X] [T2Space X] [SigmaCompactSpace X]
    {A : Type} {c : A → OpenPartialHomeomorph X (ANNS.BoxFormStokes.Model n)}
    {C : ANNS.OrientedAtlasIntegral.OrientedCover c}
    {p : X → M} {ν : Measure X} {k : Background E M} {b : E ≃ₗ[ℂ] (ι → ℂ)}


namespace Model
variable (m : Model C p ν k b) {f Φ : M → ℝ} {χ : ℝ → ℝ} {s c₀ : ℝ} {S : Set X}

theorem lift_zero (hf : Regular E p f) (x : X) (hx : f (p x) = 0) :
    m.ev x (m.lift f) = 0 := by
  rw [m.value hf,hx,Complex.ofReal_zero,put_scalar,map_zero]

theorem vanish_inside_of_levi (hf : Regular E p f) (hu : Regular E p Φ)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    (hi : ∀ x, x ∉ S → (f ∘ p) x ≤ s + 1 → levi E Φ (p x) = 0)
    (W : m.B) (x : X) (hx : x ∉ S) :
    m.ev x (m.lift (inside χ s ∘ f) * (m.D.ddc (m.lift Φ) * W)) = 0 := by
  rw [map_mul]
  by_cases he : (f ∘ p) x ≤ s + 1
  · rw [map_mul,m.ddc hu,hi x hx he,map_zero,zero_mul,mul_zero]
  · have hlt : s + 1 < f (p x) := lt_of_not_ge he
    rw [m.lift_zero (hf.comp (smooth_inside hc s)) x (hχ.left (s - f (p x)) (by linarith)),
      zero_mul]

theorem vanish_outside (hf : Regular E p f) (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    (ho : Mass.band (f ∘ p) s ⊆ S) (x : X) (hx : x ∉ S) :
    m.ev x (m.lift (outside (Mass.kappa χ) s ∘ f)) = 0 := by
  have hlt : 3 < |f (p x) - s| := lt_of_not_ge (fun ht => hx (ho ht))
  exact m.lift_zero (hf.comp (smooth_outside (kappa_smooth hc) s)) x (hχ.kappa_zero hlt.le)

variable [OpensMeasurableSpace X] [IsFiniteMeasure ν]

/-- The general potential only needs a compact cut for its Levi form. -/
theorem level_of_vanish (hf : Regular E p f) (hu : Regular E p Φ)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    (hs : IsCompact S) (hi : ∀ x, x ∉ S → (f ∘ p) x ≤ s + 1 → levi E Φ (p x) = 0)
    (ho : Mass.band (f ∘ p) s ⊆ S) :
    ∃ q : Level (m.volume hu) (f ∘ p) χ s,
      Evaluation q ∧ q.W = m.Ω ^ (Fintype.card ι - 2) ∧
        q.Z = m.Ω ^ (Fintype.card ι - 1) ∧ q.P = m.lift f := by
  have hk := kappa_smooth hc
  have hH := hf.comp (smooth_inside hc s)
  have hH₁ := hf.comp (smooth_inside (deriv_smooth hc) s)
  have hH₂ := hf.comp (smooth_inside (deriv_smooth (deriv_smooth hc)) s)
  have hK := hf.comp (smooth_outside hk s)
  have hK₁ := hf.comp (smooth_outside (deriv_smooth hk) s)
  have hK₂ := hf.comp (smooth_outside (deriv_smooth (deriv_smooth hk)) s)
  let q : Level (m.volume hu) (f ∘ p) χ s := {
    W := m.Ω ^ (Fintype.card ι - 2)
    Z := m.Ω ^ (Fintype.card ι - 1)
    P := m.lift f
    H := m.lift (inside χ s ∘ f)
    H₁ := m.lift (inside (deriv χ) s ∘ f)
    H₂ := m.lift (inside (deriv (deriv χ)) s ∘ f)
    K := m.lift (outside (Mass.kappa χ) s ∘ f)
    K₁ := m.lift (outside (deriv (Mass.kappa χ)) s ∘ f)
    K₂ := m.lift (outside (deriv (deriv (Mass.kappa χ))) s ∘ f)
    dW := (m.power_closed _).1
    dcW := (m.power_closed _).2
    dZ := (m.power_closed _).1
    dcZ := (m.power_closed _).2
    weight := m.lift_mul hH
    comm := m.lift_comm hH _
    dcH := by rw [m.dc_comp hf (smooth_inside hc s),m.lift_inside hf hc,neg_mul]
    dH₁ := by rw [m.d_comp hf (smooth_inside (deriv_smooth hc) s),
      m.lift_inside hf (deriv_smooth hc),neg_mul]
    evenH₁ := m.even hH₁
    dcK := by rw [m.dc_comp hf (smooth_outside hk s),m.lift_outside hk]
    dK := by rw [m.d_comp hf (smooth_outside hk s),m.lift_outside hk]
    dK₁ := by rw [m.d_comp hf (smooth_outside (deriv_smooth hk) s),m.lift_outside (deriv_smooth hk)]
    evenK := m.even hK
    evenK₁ := m.even hK₁
    swap := m.anti hf
    alt := m.square_zero hf
    commuteθ := m.commute_dc hf
    supportH := m.compact_of_vanish hs _ (m.vanish_inside_of_levi hf hu hc hχ hi _)
    supportP := m.compact_of_vanish hs _ (by
      intro x hx
      rw [map_mul,map_mul,m.vanish_outside hf hc hχ ho x hx,zero_mul,zero_mul])
    supportK := m.compact_of_vanish hs _ (by
      intro x hx
      rw [map_mul,m.vanish_outside hf hc hχ ho x hx,zero_mul]) }
  refine ⟨q,⟨?_,m.lift_mul hH₁,m.lift_mul hH₂,m.lift_mul hK,m.lift_mul hK₁,m.lift_mul hK₂,
    m.lift_comm hK _,m.commute_radial hu hf⟩,rfl,rfl,rfl⟩
  intro a d x
  change m.coeff (a - d) x = m.coeff a x - m.coeff d x
  rw [coeff,coeff,coeff,map_sub,map_sub,Complex.sub_re]

/-- Construct the complete calculus and top-coefficient package for a level.
The equalities for W, Z, P keep the witnesses usable by the pointwise
Kähler identities. -/
theorem level (hf : Regular E p f) (hΦ : Regular E p Φ)
    (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ)
    (hs : IsCompact S) (hi : ∀ x, c₀ ≤ Φ (p x) → (f ∘ p) x ≤ s + 1 → x ∈ S)
    (ho : Mass.band (f ∘ p) s ⊆ S) :
    ∃ q : Level (m.volume (hΦ.comp (Cutoff.smooth_truncate c₀))) (f ∘ p) χ s,
      Evaluation q ∧ q.W = m.Ω ^ (Fintype.card ι - 2) ∧
        q.Z = m.Ω ^ (Fintype.card ι - 1) ∧ q.P = m.lift f := by
  apply m.level_of_vanish hf (hΦ.comp (Cutoff.smooth_truncate c₀)) hc hχ hs _ ho
  intro x hx hs'
  exact (hΦ x).truncate_off (lt_of_not_ge fun ht => hx (hi x ht hs'))

end Model
end DivisorNeighborhoods.Kahler
