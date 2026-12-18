module

public import Bridges.BandGrowth
public import Bridges.BandZero
public import Bridges.OpenMetric
public import Bridges.Equation417

/-!
# The band inequalities of Lemma 4.2 on the punctured domain

First derive (4.11)–(4.16) for every smooth cutoff before imposing
any gap between the exponents. Then apply the volume estimate to deduce
vanishing, including the endpoint, on this same volume measure.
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

/-- A direct account of the old LocalForms data and every band estimate.
No initial bound for the mass or derivatives of u occurs. -/
theorem estimates_4_11_to_16_supported (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y))
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ U ∧
      ∀ x ∈ U \ Y, x ∉ T → levi (H n) u x = 0)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      0 ≤ u y ∧ u y ≤ B * H₀.radius cover D y ^ (-β))
    (he : derivativeBounds Ω.toBackground Y (Hμ.weight cover D) (H₀.radius cover D) μ) :
    let X := ↥(U \ Y)
    letI : MeasurableSpace X := borel X
    letI : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
    let p : X → M := Subtype.val
    let f := Hμ.weight cover D
    (∃! ν : Measure X, Ω.IsVolume p ν) ∧
    ∀ ν : Measure X, Ω.IsVolume p ν →
      RadiusBands (f ∘ p) (H₀.radius cover D ∘ p) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → Mass.Cutoff χ →
        HasLocalForms Ω p ν u (Hμ.metric cover) (D.sectionD cover) χ ∧
        UniformBands ν (u ∘ p) (f ∘ p) χ μ β (matrixField Ω.toBackground p)
          (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) := by
  let X := ↥(U \ Y)
  let p : X → M := Subtype.val
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : Nonempty X := (D.puncture_nonempty cover hne hU hy).to_subtype
  have hD := D.zero_set cover
  have hset : {z | D.sectionD cover z = 0} ∪ range p = U := by
    rw [← hD,show range p = U \ Y from Subtype.range_val,union_sdiff_self,union_eq_self_of_subset_left hy]
  have r : Region (D.sectionD cover) p (closure U) := by
    refine ⟨Topology.IsEmbedding.subtypeVal,?_,hset.symm ▸ hU,hK,fun x => subset_closure x.property.1⟩
    intro x hx
    exact x.property.2 (by change p x ∈ Y; rw [hD]; exact hx)
  have hY' : IsCompact {z | D.sectionD cover z = 0} := hD ▸ hY
  have : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H n) M
  have : LocallyCompactSpace X := (r.open_embedding hY').locallyCompactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (H n) M
  have : SecondCountableTopology X := r.embedding.secondCountableTopology
  have hs := D.small_of_bounds cover Ω.toBackground H₀ Hμ hU hy hK he
  refine ⟨Ω.exists_unique_volume (by rw [dimension]; omega) (r.open_embedding hY') hK r.inside,?_⟩
  intro ν hv
  refine uniform_of_volume Ω hn hv r hY' (D.section_continuous cover)
    (fun x => Hμ.smooth_potential cover D x.property.2) hs
    (fun x => hu.at_point (hU.sdiff hY.isClosed) x.property) (fun x => hu.semipos _ x.property)
    ?_ hb ?_
  · obtain ⟨T,hT,hsub,ht⟩ := hl
    exact ⟨T,hT,hset.symm ▸ hsub,fun x => ht _ x.property⟩
  obtain ⟨B,hB,hg'⟩ := hg
  have e := r.map_nearZeros
  rw [← hD] at e
  rw [← e,eventually_map] at hg'
  exact ⟨B,hB,hg'⟩

/-- The band estimates for the outer zero condition of v7. -/
theorem estimates_4_11_to_16 (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y)) (hz : OuterZero u U Y)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      0 ≤ u y ∧ u y ≤ B * H₀.radius cover D y ^ (-β))
    (he : derivativeBounds Ω.toBackground Y (Hμ.weight cover D) (H₀.radius cover D) μ) :
    let X := ↥(U \ Y)
    letI : MeasurableSpace X := borel X
    letI : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
    let p : X → M := Subtype.val
    let f := Hμ.weight cover D
    (∃! ν : Measure X, Ω.IsVolume p ν) ∧
    ∀ ν : Measure X, Ω.IsVolume p ν →
      RadiusBands (f ∘ p) (H₀.radius cover D ∘ p) ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → Mass.Cutoff χ →
        HasLocalForms Ω p ν u (Hμ.metric cover) (D.sectionD cover) χ ∧
        UniformBands ν (u ∘ p) (f ∘ p) χ μ β (matrixField Ω.toBackground p)
          (hessianMatrix n u ∘ p) (hessianMatrix n f ∘ p) (gradientMatrix n f ∘ p) :=
  estimates_4_11_to_16_supported cover Ω D H₀ Hμ hn hY hne hU hy hK hu
    (hz.compact hY.isClosed hU hK) hb hg he

/-- Vanishing with the weak gap and compact support of the Levi form up to Y. -/
theorem lemma_4_2_supported (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y))
    (hl : ∃ T : Set M, IsCompact T ∧ T ⊆ U ∧
      ∀ x ∈ U \ Y, x ∉ T → levi (H n) u x = 0)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      0 ≤ u y ∧ u y ≤ B * H₀.radius cover D y ^ (-β))
    (he : derivativeBounds Ω.toBackground Y (Hμ.weight cover D) (H₀.radius cover D) μ)
    (hgap : β + 1 ≤ (μ : ℝ)) :
    let X := ↥(U \ Y)
    letI : MeasurableSpace X := borel X
    (∃! ν : Measure X, Ω.IsVolume Subtype.val ν) ∧
    ∀ ν : Measure X, Ω.IsVolume Subtype.val ν → Ω.ZeroMass Subtype.val u ν := by
  let X := ↥(U \ Y)
  let p : X → M := Subtype.val
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : SigmaCompactSpace X := domain_sigma (H n) (hU.sdiff hY.isClosed)
  obtain ⟨hv,hb'⟩ := estimates_4_11_to_16_supported cover Ω D H₀ Hμ hn hY hne hU hy hK hu hl hb hg he
  refine ⟨hv,?_⟩
  intro ν hν
  obtain ⟨χ,hχ,hc⟩ := Mass.exists_smooth_cutoff
  have h₁ := ((hb' ν hν).2 χ hc hχ).2
  have hf : Measurable (Hμ.weight cover D ∘ p) := by
    apply (Metric.continuous_logWeight (Hμ.metric cover) (D.sectionD cover) p
      (D.section_continuous cover) continuous_subtypeVal _).measurable
    intro x hx
    exact x.property.2 (by change p x ∈ Y; rw [D.zero_set cover]; exact hx)
  exact zero_of_uniform Ω hn hν continuous_subtypeVal
    (fun x => hu.at_point (hU.sdiff hY.isClosed) x.property) (fun x => hu.semipos _ x.property)
    hf hχ h₁ hgap

/-- Vanishing with the weak gap and eventual nonnegativity. -/
theorem lemma_4_2_endpoint (Ω : Kahler.Form (H n) M) (D : Equations Y L) (H₀ Hμ : Reference L)
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U) (hK : IsCompact (closure U))
    (hu : SmoothPsh (H n) u (U \ Y)) (hz : OuterZero u U Y)
    (hb : 0 ≤ β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      0 ≤ u y ∧ u y ≤ B * H₀.radius cover D y ^ (-β))
    (he : derivativeBounds Ω.toBackground Y (Hμ.weight cover D) (H₀.radius cover D) μ)
    (hgap : β + 1 ≤ (μ : ℝ)) :
    let X := ↥(U \ Y)
    letI : MeasurableSpace X := borel X
    (∃! ν : Measure X, Ω.IsVolume Subtype.val ν) ∧
    ∀ ν : Measure X, Ω.IsVolume Subtype.val ν → Ω.ZeroMass Subtype.val u ν :=
  lemma_4_2_supported cover Ω D H₀ Hμ hn hY hne hU hy hK hu
    (hz.compact hY.isClosed hU hK) hb hg he hgap

end DivisorNeighborhoods.VersionSeven
