module

public import Bridges.Levels
public import Bridges.Reduction

/-!
# From one Kähler model to all the LocalForms data

Eigenvectors are chosen separately at each point. Continuity of the
density follows from the smooth top form, without a continuity assertion
about the chosen eigenvectors or the ordering of the eigenvalues.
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

variable {F : Type} {V : M → Type}
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℂ (V y)]
    [TopologicalSpace (TotalSpace F V)]
    {σ : ∀ y, V y} {g : ContinuousMetric F V} {K : Set M} {Φ : M → ℝ}
    {c₀ : ℝ}


section Spectrum
variable (k : Background E M) (b : E ≃ₗ[ℂ] (ι → ℂ)) (hΦ : Regular E p Φ) (c₀ : ℝ)

def leviSpectrum (x : X) := (hΦ x).real.values (k.frame b (p x))

def spectrum (x : X) := ((hΦ x).truncate_real c₀).values (k.frame b (p x))

omit [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X] in
theorem spectrum_nonneg (hp : ∀ x v, 0 ≤ thetaEntry (levi E Φ (p x)) v) (x : X) (i : ι) :
    0 ≤ spectrum k b hΦ c₀ x i :=
  ((hΦ x).truncate_real c₀).values_nonneg _ ((hΦ x).truncate_pos (hp x) c₀) i

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem rank_congr {a d : Piece E 2} (he : a = d) (ha : Real11 a) (hd : Real11 d) :
    (ha.matrix b).rank = (hd.matrix b).rank := by subst d; rfl

omit [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [SigmaCompactSpace X] in
theorem spectrum_rank (x : X) (hx : c₀ + 1 < Φ (p x)) :
    Growth.leviRank (spectrum k b hΦ c₀ x) =
      ((hΦ x).real.matrix (k.frame b (p x))).rank :=
  (((hΦ x).truncate_real c₀).rank _).trans
    (rank_congr _ ((hΦ x).truncate_eq hx) _ _)

end Spectrum

namespace Model
variable [OpensMeasurableSpace X] [IsFiniteMeasure ν] (m : Model C p ν k b)

omit [OpensMeasurableSpace X] [IsFiniteMeasure ν] in
theorem power_eval (x : X) (j : ℕ) :
    m.ev x (m.Ω ^ j) = put (omega (k.frame b (p x))) ^ j := by
  rw [map_pow,m.omega_eval]

theorem mass_of_regular (hn : 2 ≤ Fintype.card ι) (hΦ : Regular E p Φ) (x : X) :
    let t := m.D.ddc (m.lift Φ)
    m.coeff (t * (t * m.Ω ^ (Fintype.card ι - 2))) x =
      wFactor ι * Trace.wedgeCoefficient (leviSpectrum k b hΦ x) := by
  exact (m.reading hΦ x).square hn (A := m.D.ddc (m.lift Φ))
    (W := m.Ω ^ (Fintype.card ι - 2)) (m.ddc hΦ x) ((hΦ x).real)
    (m.power_eval x _)

theorem mass (hn : 2 ≤ Fintype.card ι) (hΦ : Regular E p Φ) (c₀ : ℝ) (x : X) :
    let t := m.D.ddc (m.lift (Cutoff.truncate c₀ ∘ Φ))
    m.coeff (t * (t * m.Ω ^ (Fintype.card ι - 2))) x =
      wFactor ι * Trace.wedgeCoefficient (spectrum k b hΦ c₀ x) := by
  exact m.mass_of_regular hn (hΦ.comp (Cutoff.smooth_truncate c₀)) x

include m in
theorem continuous_density (hn : 2 ≤ Fintype.card ι) (hΦ : Regular E p Φ) (c₀ : ℝ) :
    Continuous (Growth.density ∘ spectrum k b hΦ c₀) := by
  let t := m.D.ddc (m.lift (Cutoff.truncate c₀ ∘ Φ))
  let a := t * (t * m.Ω ^ (Fintype.card ι - 2))
  have he : (Growth.density ∘ spectrum k b hΦ c₀) = ENNReal.ofReal ∘ m.coeff a :=
    funext fun x => congrArg ENNReal.ofReal (m.mass hn hΦ c₀ x).symm
  rw [he]
  exact ENNReal.continuous_ofReal.comp (m.continuous a)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]

include m in
omit [T2Space M] in
/-- All the form data for an arbitrary smooth potential on the puncture.
Compactness is needed only for the products inside Stokes' formula. -/
theorem localForms_of_vanish (hn : 2 ≤ Fintype.card ι) (hu : Regular E p Φ)
    (hcut : ∀ᶠ s in atTop, ∃ S : Set X, IsCompact S ∧
      (∀ x, x ∉ S → Metric.logWeight g σ p x ≤ s + 1 → levi E Φ (p x) = 0) ∧
      Mass.band (Metric.logWeight g σ p) s ⊆ S)
    (hlog : ∀ x y, p x ∈ (chartAt E y).source →
      ContDiffAt ℝ ∞ (ψ E g σ y) (chartAt E y (p x)))
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) :
    ∃ d : Reduction.LocalForms E C σ p ν (Φ ∘ p)
      (leviSpectrum k b hu) g χ (fun y => k.length y.val), ∀ y, d.U y = univ := by
  have hf : Regular E p (potential g σ) :=
    fun x => hlog x (p x) (mem_chart_source E _)
  refine ⟨⟨m.B,m.D,m.rep,m.volume hu,fun _ => univ,fun _ => univ_mem,?_⟩,fun _ => rfl⟩
  filter_upwards [hcut] with s hs
  obtain ⟨S,hS,hi,hout⟩ := hs
  obtain ⟨q,he,hW,hZ,hP⟩ := m.level_of_vanish hf hu hc hχ hS (s := s) hi hout
  refine ⟨q,he,fun x => ?_,?_⟩
  · rw [Level.bulk,hW]
    exact m.mass_of_regular hn hu x
  intro x _ y _ hy
  obtain ⟨hθ,hg⟩ := change_weight hy ((hlog x y.val hy).of_le (by simp))
  apply (m.reading hu x).axes (q := q) hn (hu x).real (hf x).real
    (m.ddc hu x) _ _ _ (f := diff E (potential g σ) (p x)) _ (change E (p x) y.val)
    (k.unit_bound b hy) hθ hg
  · rw [hP]; exact m.ddc hf x
  · rw [hW]; exact m.power_eval x _
  · rw [hZ]; exact m.power_eval x _
  · rw [Coefficients.gradient,hP]; exact m.radial hf x

include m in
/-- Derive every field of the previous level-dependent interface. -/
theorem localForms (hn : 2 ≤ Fintype.card ι) (r : Region σ p K)
    (hσ : Continuous (fun y => (⟨y, σ y⟩ : TotalSpace F V)))
    (hΦ : Regular E p Φ) (hΦK : ContinuousOn Φ (K \ {y | σ y = 0}))
    (ho : OuterBound σ p K Φ c₀) (ht : Tendsto (Φ ∘ p) (Metric.nearZeros σ p) atTop)
    (hlog : ∀ x y, p x ∈ (chartAt E y).source →
      ContDiffAt ℝ ∞ (ψ E g σ y) (chartAt E y (p x)))
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hχ : Mass.Cutoff χ) :
    Nonempty (Reduction.LocalForms E C σ p ν (Cutoff.truncate c₀ ∘ (Φ ∘ p))
      (spectrum k b hΦ c₀) g χ (fun y => k.length y.val)) := by
  refine ⟨(m.localForms_of_vanish hn (hΦ.comp (Cutoff.smooth_truncate c₀)) ?_ hlog hc hχ).choose⟩
  filter_upwards [r.common_cut hσ hΦK ho ht g] with s hs
  obtain ⟨S,hS,hi,hout⟩ := hs
  refine ⟨S,hS,?_,hout⟩
  intro x hx hs'
  exact (hΦ x).truncate_off (lt_of_not_ge fun ht' => hx (hi x ht' hs'))

end Model
end DivisorNeighborhoods.Kahler
