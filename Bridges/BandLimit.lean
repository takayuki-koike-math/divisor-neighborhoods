module

public import Bridges.BandDivisor

/-!
# Common limit at the endpoint

The same representative of the Kähler volume is used in the bulk and
in the Stokes formula for the levels. Once its square mass is zero,
the cutoff assertion is valid for every real weight.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open Lecture Set Filter Kahler Ueda MeasureTheory ANNS.ChapterIII ComplexTangent
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [IsManifold 𝓘(ℂ,H n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {Y U : Set M} {u Φ : M → ℝ} {β : ℝ} {μ : ℕ}
    {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := H n) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i)

/-- The levels, total mass and all cutoff integrals in (4.17). -/
theorem equation_4_17_endpoint (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y)) (hz : OuterZero u U Y)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      u y ≤ B * H₀.radius cover D y ^ (-β))
    (he : derivativeBounds Ω.toBackground Y (Hμ.weight cover D) (H₀.radius cover D) μ)
    (hgap : β + 1 ≤ (μ : ℝ)) (ht : Tendsto u (punctured Y) atTop) :
    let X := ↥(U \ Y)
    letI : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
    letI : MeasurableSpace X := borel X
    let p : X → M := Subtype.val
    let f := fun x => ENNReal.ofReal (Ω.squareCoefficient u (p x))
    let S := {t | RegularValue (H n) u (U \ Y) t}
    (∃! ν : Measure X, Ω.IsVolume p ν) ∧
    ∀ ν : Measure X, Ω.IsVolume p ν →
      Ω.ZeroMass p u ν ∧
      (∀ t ∈ S, 0 < t → Ω.HasDNFS p u t 0 ∧ ∀ F, Ω.HasDNFS p u t F → F = 0) ∧
      (∀ G : ℝ → ℂ, (∀ t ∈ S, 0 < t → Ω.HasDNFS p u t (G t)) →
        Tendsto G (atTop ⊓ 𝓟 S) (𝓝 0)) ∧
      (∀ (ψ : X → ℝ) (χ : ℝ → ℝ), Mass.Cutoff χ → Mass.truncated ν f ψ χ = 0 ∧
        Tendsto (Mass.truncated ν f ψ χ) atTop (𝓝 0)) := by
  let X := ↥(U \ Y)
  let : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
  let : MeasurableSpace X := borel X
  let p : X → M := Subtype.val
  let f := fun x => ENNReal.ofReal (Ω.squareCoefficient u (p x))
  let S := {t | RegularValue (H n) u (U \ Y) t}
  obtain ⟨B,hB,hg'⟩ := hg
  obtain ⟨hex,hzero⟩ := lemma_4_2_endpoint cover Ω D H₀ Hμ hn hY hne hU hy hK hu hz hb
    ⟨B,hB,(ht.eventually (eventually_ge_atTop 0)).and hg'⟩ he hgap
  refine ⟨hex,?_⟩
  intro ν hv
  have hmass := hzero ν hv
  have hreg := (equation_4_3 Ω (by rw [dimension]; exact hn) hY.isClosed hU (D.puncture_nonempty cover hne hU hy)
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
  refine ⟨hmass,hl,?_,?_⟩
  · intro G hG
    apply tendsto_const_nhds.congr'
    exact eventually_inf_principal.mpr
      ((eventually_gt_atTop (0 : ℝ)).mono fun t hpt hr => ((hl t hr hpt).2 _ (hG t hr hpt)).symm)
  · intro ψ χ hχ
    have heq : Mass.truncated ν f ψ χ = 0 := by
      funext s
      exact le_bot_iff.mp ((Mass.truncated_le hχ s).trans_eq hmass.nonnegative)
    rw [heq]
    exact ⟨rfl,tendsto_const_nhds⟩

end DivisorNeighborhoods.VersionSeven
