module

public import Bridges.EdgeLowerCut

/-!
# Lemma 4.2 from a one-sided upper bound

The sign of u, lower growth and divergence at Y play no role. Truncate
below the value of interest and below the outer collar at the same time.
The truncated function is pluriharmonic near the outer boundary, as needed
for Stokes. The cutoff is affine near the tested point.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open Exterior Lecture Set Filter Kahler Ueda MeasureTheory ANNS.ChapterIII ComplexTangent
open scoped Kahler.TangentNorm Topology Manifold ContDiff ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (H n) M]
    [IsManifold 𝓘(ℂ,H n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {Y U : Set M} {u Φ : M → ℝ} {β : ℝ} {μ : ℕ}
    {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := H n) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i)

/-- All lower cutoffs compatible with an outer pluriharmonic collar.
They live on the very same volume measure. -/
theorem lower_cuts (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y)) (hz : OuterLevi (H n) u U Y)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      u y ≤ B * H₀.radius cover D y ^ (-β))
    (he : Hμ.smallCurvature cover Ω.toBackground Y (H₀.radius cover D) μ)
    (hgap : β + 1 ≤ (μ : ℝ)) :
    let X := ↥(U \ Y)
    letI : MeasurableSpace X := borel X
    (∃! ν : Measure X, Ω.IsVolume Subtype.val ν) ∧
    ∃ a : ℝ, ∀ c : ℝ, c + 1 < a → ∀ ν : Measure X, Ω.IsVolume Subtype.val ν →
      Ω.ZeroMass Subtype.val (Cutoff.truncate c ∘ u) ν := by
  let X := ↥(U \ Y)
  let : MeasurableSpace X := borel X
  obtain ⟨a,T,hT,hsub,hT'⟩ := hz
  have hd := ((Reference.estimates_iff_curvature cover Ω.toBackground D H₀ Hμ hY).mpr he).bounds
  have hm (c : ℝ) (hc : c + 1 < a) :
      (∃! ν : Measure X, Ω.IsVolume Subtype.val ν) ∧
      ∀ ν : Measure X, Ω.IsVolume Subtype.val ν → Ω.ZeroMass Subtype.val (Cutoff.truncate c ∘ u) ν := by
    have hv : SmoothPsh (H n) (Cutoff.truncate c ∘ u) (U \ Y) :=
      ⟨(Cutoff.smooth_truncate c).contMDiff.comp_contMDiffOn hu.smooth,
        fun x hx => (hu.at_point (hU.sdiff hY.isClosed) hx).truncate_pos (hu.semipos x hx) c⟩
    apply lemma_4_2_supported cover Ω D H₀ Hμ hn hY hne hU hy hK hv _ hb
      (H₀.upper_truncations cover D hb hg c) hd hgap
    refine ⟨T,hT,hsub,?_⟩
    intro x hx hn'
    obtain ⟨hx',he'⟩ := hT' x hx hn'
    exact ((hu.at_point (hU.sdiff hY.isClosed) hx).truncate_eq (hc.trans_le hx')).trans he'
  exact ⟨(hm (a-2) (by linarith)).1,a,fun c hc => (hm c hc).2⟩

/-- No lower bound at Y is required, even for a bounded-above function.
In the outer collar only a lower bound and vanishing of the Levi form enter. -/
theorem lemma_4_2_upper (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y)) (hz : OuterLevi (H n) u U Y)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      u y ≤ B * H₀.radius cover D y ^ (-β))
    (he : Hμ.smallCurvature cover Ω.toBackground Y (H₀.radius cover D) μ)
    (hgap : β + 1 ≤ (μ : ℝ)) :
    let X := ↥(U \ Y)
    letI : MeasurableSpace X := borel X
    (∃! ν : Measure X, Ω.IsVolume Subtype.val ν) ∧
    ∀ ν : Measure X, Ω.IsVolume Subtype.val ν → Ω.ZeroMass Subtype.val u ν := by
  let X := ↥(U \ Y)
  let p := (Subtype.val : X → M)
  let : MeasurableSpace X := borel X
  obtain ⟨hν,a,hm⟩ := lower_cuts cover Ω D H₀ Hμ hn hY hne hU hy hK hu hz hb hg he hgap
  refine ⟨hν,?_⟩
  intro ν hv
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  have hs (x : X) : SmoothAt (H n) u (p x) := hu.at_point (hU.sdiff hY.isClosed) x.property
  have hw (x : X) : put (leviForm (H n) u (p x)) * (put (leviForm (H n) u (p x)) *
      put (Ω.sectionForm (p x)) ^ (Module.finrank ℂ (H n) - 2)) = 0 := by
    let c := min a (u (p x)) - 2
    have hc : c + 1 < a := by dsimp [c]; linarith [min_le_left a (u (p x))]
    have hx : c + 1 < u (p x) := by dsimp [c]; linarith [min_le_right a (u (p x))]
    have he' : leviForm (H n) (Cutoff.truncate c ∘ u) (p x) = leviForm (H n) u (p x) := by
      rw [leviForm,leviForm,(hs x).truncate_eq hx]
    rw [← he']
    exact (hm c hc ν hv).wedge_zero x
  have hz' (x : X) : Ω.squareCoefficient u (p x) = 0 := by
    have he' := hw x
    rw [Ω.square_eq hn' (hs x),smul_eq_zero,or_iff_left (Ω.volumeAt_ne_zero (p x)),
      Complex.ofReal_eq_zero] at he'
    exact he'
  refine ⟨?_,?_,?_,hz',hw,fun x => (Ω.square_zero_iff hn' (hs x)
    (hu.semipos _ x.property)).mp (hw x)⟩
  · change (∫⁻ x, ENNReal.ofReal (Ω.squareCoefficient u (p x)) ∂ν) = 0
    simp [hz']
  · rw [show Ω.squareCoefficient u ∘ Subtype.val = (fun _ : X => (0 : ℝ)) from funext hz']
    exact integrable_zero _ _ _
  · change (∫ x, Ω.squareCoefficient u (p x) ∂ν) = 0
    simp [hz']

end DivisorNeighborhoods.VersionSeven
