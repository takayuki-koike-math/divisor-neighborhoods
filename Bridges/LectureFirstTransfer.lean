module

public import Bridges.LectureIntegrations
public import Bridges.LectureDisc

/-!
# The first integration by parts before finiteness of total mass

Use the extended integral in (4.8) and (4.9). Only each individual
cutoff mass is identified with an ordinary finite integral. The last
term of the first transfer involves the curvature, not its absolute value.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Lecture
open ANNS.ChapterIII ComplexTangent Bidegree OneOne
open Exterior Kahler
open scoped Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory Set Filter ComplexGeometry
open scoped Manifold ContDiff Topology ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h) {u f : X → ℝ} {χ : ℝ → ℝ}
    {P : Type} [MeasurableSpace P] {ν : Measure P} {s : ℝ}
    {B U T G : P → Mat n} {φ ψ : P → ℝ}

theorem IntegralPair.nonnegative {l r w q : P → ℝ} (m : IntegralPair ν l r)
    (he : ∀ x, l x = w x * q x) (hw : ∀ x, 0 ≤ w x) (hq : ∀ x, 0 ≤ q x) :
    0 ≤ (∫ x, r x ∂ν) ∧
    (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (q x) ∂ν) =
      ENNReal.ofReal (∫ x, r x ∂ν) := by
  have h : ∀ x, 0 ≤ l x := fun x => (he x).symm ▸ mul_nonneg (hw x) (hq x)
  rw [← m.eq, ofReal_integral_eq_lintegral_ofReal m.left (Eventually.of_forall h)]
  refine ⟨integral_nonneg h, lintegral_congr fun x => ?_⟩
  rw [he x, ENNReal.ofReal_mul (hw x)]

/-- Matrix expression for the signed integrand on the right of (4.10). -/
def firstTerm (φ ψ : P → ℝ) (χ : ℝ → ℝ) (s : ℝ) (B U T G : P → Mat n) (x : P) : ℝ :=
  φ x * (deriv (deriv χ) (s - ψ x) * mixedDensity (B x) (G x) (U x) -
    deriv χ (s - ψ x) * mixedDensity (B x) (T x) (U x))

theorem MatrixIntegrations.eq_first (m : MatrixIntegrations ν φ ψ χ s B U T G)
    (hχ : Mass.Cutoff χ) {q : P → ℝ} (he : ∀ x, mixedDensity (B x) (U x) (U x) = q x)
    (hq : ∀ x, 0 ≤ q x) :
    let F := firstTerm φ ψ χ s B U T G
    let M := Mass.truncated ν (fun x => ENNReal.ofReal (q x)) ψ χ s
    Integrable F ν ∧ 0 ≤ (∫ x, F x ∂ν) ∧
      M = ENNReal.ofReal (∫ x, F x ∂ν) ∧ M ≠ ⊤ := by
  have e := m.first.nonnegative (w := fun x => χ (s - ψ x)) (q := q) (fun x => by rw [he])
    (fun _ => hχ.nonneg _) hq
  exact ⟨m.first.right, e.1, e.2, e.2.trans_ne ENNReal.ofReal_ne_top⟩

variable [T2Space X] [SigmaCompactSpace X] {Y V : Set X}

/-- Equations (4.8)–(4.10). We use the disc definition of psh and
the uniquely determined measure, with no mass bound as an input. -/
theorem first_ibp_ANNS (ha : a.Kahler) (hn : 2 ≤ n) (hY : IsClosed Y)
    (hV : IsOpen V) (hsub : Y ⊆ V) (hne : (V \ Y).Nonempty) (hK : IsCompact (closure V))
    (hz : OuterZero u V Y) (hc : ContinuousOn f (closure V \ Y)) (ht : Tendsto f (punctured Y) atTop)
    (hχ : ContDiff ℝ ∞ χ) (hcut : Mass.Cutoff χ) :
    letI := h.charted
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (V \ Y) →
    Plurisubharmonic h u (V \ Y) →
    ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ f (V \ Y) →
    let Q := ↥(V \ Y)
    letI : MeasurableSpace Q := borel Q
    let p := (Subtype.val : Q → X)
    (∃! ν : Measure Q, VolumeLaw (p := p) a ν) ∧
    ∀ ν : Measure Q, VolumeLaw (p := p) a ν →
      let q := fun x => ENNReal.ofReal (squareRatio a u (p x))
      let M := Mass.truncated ν q (f ∘ p) χ
      let F := fun s => firstTerm (u ∘ p) (f ∘ p) χ s (a.val ∘ p)
        (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p)
      Monotone M ∧ Tendsto M atTop (𝓝 (∫⁻ x, q x ∂ν)) ∧
      (∀ s, M s ≠ ⊤) ∧
      ∀ᶠ s in atTop, Integrable (F s) ν ∧ 0 ≤ (∫ x, F s x ∂ν) ∧
        M s = ENNReal.ofReal (∫ x, F s x ∂ν) := by
  let := h.charted
  let := h.complex ∞
  intro hu hps hf
  let Q := ↥(V \ Y)
  let : MeasurableSpace Q := borel Q
  let p := (Subtype.val : Q → X)
  have : BorelSpace Q := ⟨rfl⟩
  have : Nonempty Q := hne.to_subtype
  have hp : Topology.IsOpenEmbedding p := (hV.sdiff hY).isOpenEmbedding_subtypeVal
  have hi : ∀ x, p x ∈ closure V := fun x => subset_closure x.property.1
  have hp' := (smooth_psh_iff h (hV.sdiff hY)).mpr ⟨hu,hps⟩
  have hr : Regular (H n) p u := fun x => hp'.at_point (hV.sdiff hY) x.property
  obtain ⟨he,hg⟩ := integrations_ANNS a ha hn hY hV hsub hne hK hz hc ht hχ hcut hu hf
  refine ⟨he,?_⟩
  intro ν hν q M F
  have hv := (volume_iff_law hp a ha (by omega) hK hi).mpr hν
  have hq : Measurable q := (continuous_ratio hp a hn hv hr).measurable.ennreal_ofReal
  have hm : Measurable (f ∘ p) := (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn).measurable
  have hmono : Monotone M := Mass.truncated_mono hcut
  refine ⟨hmono, Mass.truncated_tendsto hq hm hcut, ?_⟩
  obtain ⟨Ω,hΩ,_⟩ := hv
  have hpos (x : Q) : 0 ≤ squareRatio a u (p x) := by
    rw [square_ratio a hn Ω hΩ (hr x)]
    exact Ω.coefficient_nonneg (hr x) (hp'.semipos _ x.property)
  have htail : ∀ᶠ s in atTop, Integrable (F s) ν ∧ 0 ≤ (∫ x, F s x ∂ν) ∧
      M s = ENNReal.ofReal (∫ x, F s x ∂ν) ∧ M s ≠ ⊤ := by
    filter_upwards [hg ν hν] with s hs
    exact hs.eq_first hcut (fun x => bulk_square a hn u (p x)) hpos
  refine ⟨fun s => ?_, htail.mono fun s hs => ⟨hs.1,hs.2.1,hs.2.2.1⟩⟩
  obtain ⟨t,ht',hs⟩ := (htail.and (eventually_ge_atTop s)).exists
  exact ne_top_of_le_ne_top ht'.2.2.2 (hmono hs)

end DivisorNeighborhoods.Lecture
