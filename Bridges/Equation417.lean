module

public import Bridges.Lemma42
public import Bridges.Equation43

/-!
# The common limit in (4.17)

Under the hypotheses of Lemma 4.2 and divergence of the potential, every
positive regular level has boundary integral zero. The cutoff masses
vanish for all heights as well. The regular-value limit is a filter
statement and makes no appeal to Sard's theorem.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Set Filter MeasureTheory Kahler
open scoped Topology ContDiff Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {U Y : Set M} {u : M → ℝ}

variable {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := E) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) {β : ℝ} {μ : ℕ}

namespace VersionSeven

theorem equation_4_17 (Ω : Kahler.Form E M) (D : Equations Y L) (H Hμ : Reference L)
    (hn : 2 ≤ Module.finrank ℂ E) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh E u (U \ Y)) (h₀ : ∀ z ∈ U \ Y, 0 ≤ u z) (hz : OuterZero u U Y)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      u y ≤ B * H.radius cover D y ^ (-β))
    (hμ : β + 1 < (μ : ℝ))
    (hs : SmallMetric Ω.toBackground (Hμ.metric cover) (H.metric cover) (D.sectionD cover)
      (Subtype.val : ↥(U \ Y) → M) μ) (ht : Tendsto u (punctured Y) atTop) :
    let X := ↥(U \ Y)
    letI : SigmaCompactSpace X := domain_sigma E (hU.sdiff hY.isClosed)
    letI : MeasurableSpace X := borel X
    let p : X → M := Subtype.val
    let f := fun x => ENNReal.ofReal (Ω.squareCoefficient u (p x))
    let ψ := Metric.logWeight (Hμ.metric cover) (D.sectionD cover) p
    let S := {t | RegularValue E u (U \ Y) t}
    (∃! ν : Measure X, Ω.IsVolume p ν) ∧
    ∀ ν : Measure X, Ω.IsVolume p ν →
      (∫⁻ x, f x ∂ν) = 0 ∧
      (∀ t ∈ S, 0 < t → Ω.HasDNFS p u t 0 ∧ ∀ F, Ω.HasDNFS p u t F → F = 0) ∧
      (∀ G : ℝ → ℂ, (∀ t ∈ S, 0 < t → Ω.HasDNFS p u t (G t)) →
        Tendsto G (atTop ⊓ 𝓟 S) (𝓝 0)) ∧
      (∀ χ, Mass.Cutoff χ → Mass.truncated ν f ψ χ = 0 ∧
        Tendsto (Mass.truncated ν f ψ χ) atTop (𝓝 0)) := by
  let X := ↥(U \ Y)
  let : SigmaCompactSpace X := domain_sigma E (hU.sdiff hY.isClosed)
  let : MeasurableSpace X := borel X
  let p : X → M := Subtype.val
  let f := fun x => ENNReal.ofReal (Ω.squareCoefficient u (p x))
  let ψ := Metric.logWeight (Hμ.metric cover) (D.sectionD cover) p
  let S := {t | RegularValue E u (U \ Y) t}
  obtain ⟨hex,hzero⟩ := lemma_4_2 cover Ω D H Hμ hn hY hne hU hy hK hu h₀ hz hb hg hμ hs
  refine ⟨hex,?_⟩
  intro ν hv
  have hmass := hzero ν hv
  have hreg := (equation_4_3 Ω hn hY.isClosed hU (D.puncture_nonempty cover hne hU hy)
    hK hu hz ht).2 ν hv
  have hl (t : ℝ) (hr : t ∈ S) (hpt : 0 < t) :
      Ω.HasDNFS p u t 0 ∧ ∀ F, Ω.HasDNFS p u t F → F = 0 := by
    obtain ⟨hF,_,he⟩ := hreg t hpt hr
    have heq (F : ℂ) (h : Ω.HasDNFS p u t F) : F = 0 := by
      rw [(he F h).1]
      have hcoeff (x : X) : Ω.squareCoefficient u (p x) = 0 := hmass.coeff_zero x
      have hi : (∫ x in {z | u (p z) < t}, Ω.squareCoefficient u (p x) ∂ν) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall hcoeff)
      exact (congrArg Complex.ofReal hi).trans Complex.ofReal_zero
    obtain ⟨F,h⟩ := hF.exists
    exact ⟨heq F h ▸ h,heq⟩
  refine ⟨hmass.nonnegative,hl,?_,?_⟩
  · intro G hG
    apply tendsto_const_nhds.congr'
    exact eventually_inf_principal.mpr
      ((eventually_gt_atTop (0 : ℝ)).mono fun t hpt hr => ((hl t hr hpt).2 _ (hG t hr hpt)).symm)
  · intro χ hχ
    have heq : Mass.truncated ν f ψ χ = 0 := by
      funext s
      exact le_bot_iff.mp ((Mass.truncated_le hχ s).trans_eq hmass.nonnegative)
    rw [heq]
    exact ⟨rfl,tendsto_const_nhds⟩

end VersionSeven
end DivisorNeighborhoods
