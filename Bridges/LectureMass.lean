module

public import Bridges.LectureBounds
public import Bridges.LectureBorel

/-!
# Lemmas 4.1 and 4.2 with the lecture metric and exterior product

The metric returned by the first lemma can be supplied unchanged
to the second. The integral is the integral of the relative top
coefficient of the ANNS exterior square against the Kähler volume.
We specify that measure by the Borel chart formula in the ANNS atlas.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Lecture Kahler Assembly Filter Set Ueda MeasureTheory
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h)

namespace Lecture

variable {P : Type} [TopologicalSpace P] [MeasurableSpace P]
    {p : P → X} {ν : Measure P}

variable {u : X → ℝ}

omit [TopologicalSpace P] in
theorem mass_transfer (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ Ω : Kahler.Form (H n) X, Ω.sectionForm = toSection a.form →
      Regular (H n) p u → Ω.ZeroMass p u ν →
      (∫⁻ x, ENNReal.ofReal (squareRatio a u (p x)) ∂ν) = 0 ∧
      Integrable (squareRatio a u ∘ p) ν ∧
      (∫ x, squareRatio a u (p x) ∂ν) = 0 ∧
      ∀ x, square a u (p x) = 0 ∧ (complexHessian n u (p x)).rank ≤ 1 := by
  let := h.charted
  let := h.complex ∞
  intro Ω he hu hz
  have hr : squareRatio a u ∘ p = Ω.squareCoefficient u ∘ p :=
    funext fun x => square_ratio a hn Ω he (hu x)
  refine ⟨?_,hr.symm ▸ hz.integrable,?_,?_⟩
  · change (∫⁻ x, ENNReal.ofReal ((squareRatio a u ∘ p) x) ∂ν) = 0
    rw [hr]
    exact hz.nonnegative
  · change (∫ x, (squareRatio a u ∘ p) x ∂ν) = 0
    rw [hr]
    exact hz.integral
  · intro x
    rw [square_coefficient a hn Ω he (hu x),hz.coeff_zero,Complex.ofReal_zero,zero_smul,
      hessian_rank (hu x)]
    exact ⟨rfl,hz.rank x⟩

end Lecture

namespace VersionSeven

variable [T2Space X] [SigmaCompactSpace X] {Y U : Set X} {u : X → ℝ} {β : ℝ} {μ : ℕ}
    {J : Type} {W : J → Set X} {I : Type} {Z : I → Set X}
    {t : Ueda.Flat.Cocycle (fun i => (Subtype.val : Y → X) ⁻¹' Z i)} {R : Type}

theorem lemma_4_1_ANNS (ha : a.Kahler) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ : Reference L), IsCompact Y →
      ∀ (p : Flat.NeighborhoodCocycleExtension Y Z t R)
        (j : R → J) (hj : ∀ i, p.domain i ⊆ W (j i))
        (τ : Flat.CenterGenerator Y (Flat.comparison L p j hj)),
        InfiniteType τ → 0 < μ → ∃ Hμ : Reference L,
          estimates a Y (Hμ.weight cover D) (H₀.radius cover D) μ := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ hY p j hj τ hi hμ
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff a).mp ha).realize
  obtain ⟨Hμ,hb⟩ := lemma_4_1 cover Ω D H₀ hY p j hj τ hi hμ
  exact ⟨Hμ,(estimates_iff a Ω he (fun _ hx => Hμ.weight_smooth cover D hx)).mpr hb⟩

theorem lemma_4_2_ANNS (ha : a.Kahler) (hn : 2 ≤ n) :
    letI := h.charted
    letI := h.complex ∞
    ∀ {L : Flat.LineCocycle (E := H n) W} (cover : ∀ x : X, ∃ j, x ∈ W j)
      (D : Equations Y L) (H₀ Hμ : Reference L),
      IsCompact Y → Y.Nonempty → IsOpen U → Y ⊆ U → IsCompact (closure U) →
      ContMDiffOn 𝓘(ℝ,H n) 𝓘(ℝ) ∞ u (U \ Y) →
      (∀ x ∈ U \ Y, (complexHessian n u x).PosSemidef) →
      (∀ x ∈ U \ Y, 0 ≤ u x) → OuterZero u U Y → 0 < β →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y, u y ≤ B * H₀.radius cover D y ^ (-β)) →
      β + 1 < (μ : ℝ) → estimates a Y (Hμ.weight cover D) (H₀.radius cover D) μ →
      let P := ↥(U \ Y)
      letI : MeasurableSpace P := borel P
      (∃! ν : Measure P, VolumeLaw (p := Subtype.val) a ν) ∧
      ∀ ν : Measure P, VolumeLaw (p := Subtype.val) a ν →
        (∫⁻ x, ENNReal.ofReal (squareRatio a u x.val) ∂ν) = 0 ∧
        Integrable (squareRatio a u ∘ Subtype.val) ν ∧
        (∫ x, squareRatio a u x.val ∂ν) = 0 ∧
        ∀ x ∈ U \ Y, square a u x = 0 ∧ (complexHessian n u x).rank ≤ 1 := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ Hμ hY hne hU hy hK hs hp h₀ hz hb hg hμ hest
  let P := ↥(U \ Y)
  let : MeasurableSpace P := borel P
  let p := (Subtype.val : P → X)
  obtain ⟨Ω,he⟩ := ((Lecture.kahler_iff a).mp ha).realize
  have hu := (psh_iff (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have hb' := (estimates_iff a Ω he (fun _ hx => Hμ.weight_smooth cover D hx)).mp hest
  have hm := D.small_of_bounds cover Ω.toBackground H₀ Hμ hU hy hK hb'.bounds
  have hn' : 2 ≤ Module.finrank ℂ (H n) := by rw [dimension]; exact hn
  obtain ⟨hv,hh⟩ := lemma_4_2 cover Ω D H₀ Hμ hn' hY hne hU hy hK hu h₀ hz hb hg hμ hm
  have : BorelSpace P := ⟨rfl⟩
  have : Nonempty P := (D.puncture_nonempty cover hne hU hy).to_subtype
  have ho : Topology.IsOpenEmbedding p := (hU.sdiff hY.isClosed).isOpenEmbedding_subtypeVal
  have hvol (ν : Measure P) : VolumeLaw (p := p) a ν ↔ Ω.IsVolume p ν :=
    (volume_iff_law ho a ha (by omega) hK (fun x => subset_closure x.property.1)).symm.trans
      (volume_iff a Ω he)
  refine ⟨?_,?_⟩
  · obtain ⟨ν,hν,hunique⟩ := hv
    exact ⟨ν,(hvol ν).mpr hν,fun η hη => hunique η ((hvol η).mp hη)⟩
  · intro ν hν
    have hr : Regular (H n) p u := fun x => hu.at_point (hU.sdiff hY.isClosed) x.property
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mass_transfer a hn Ω he hr (hh ν ((hvol ν).mp hν))
    exact ⟨h₁,h₂,h₃,fun x hx => h₄ ⟨x,hx⟩⟩

end VersionSeven
end DivisorNeighborhoods
