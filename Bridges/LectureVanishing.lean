module

public import Bridges.LecturePieces
public import Bridges.LectureMass

/-!
# Lemma 4.2 using only complex coordinate integrals

The subdivision exists by relative compactness. For every such
subdivision, each local summand is integrable and both sums vanish.
The proof first uses the integral on the domain and its coordinate
formula. It does not assume finiteness of the total positive integral.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.VersionSeven
open ANNS.ChapterIII ComplexTangent ComplexGeometry
open Lecture Kahler Filter Set MeasureTheory
open scoped Topology ContDiff Manifold ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    {h : A.Pure n} (a : Fundamental.Metric h)
    [T2Space X] [SigmaCompactSpace X] {Y U : Set X} {u : X → ℝ} {β : ℝ} {μ : ℕ}
    {J : Type} {W : J → Set X}

theorem lemma_4_2_charts (ha : a.Kahler) (hn : 2 ≤ n) :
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
      let p := (Subtype.val : P → X)
      Nonempty (Pieces A p n univ) ∧
        ∀ R : Pieces A p n univ, R.positiveSum a u = 0 ∧
          R.IntegrablePieces a u ∧ R.integralSum a u = 0 := by
  let := h.charted
  let := h.complex ∞
  intro L cover D H₀ Hμ hY hne hU hy hK hs hp h₀ hz hb hg hμ hest
  let P := ↥(U \ Y)
  let : MeasurableSpace P := borel P
  let p := (Subtype.val : P → X)
  have : BorelSpace P := ⟨rfl⟩
  have : Nonempty P := (D.puncture_nonempty cover hne hU hy).to_subtype
  have ho : Topology.IsOpenEmbedding p := (hU.sdiff hY.isClosed).isOpenEmbedding_subtypeVal
  have hi : ∀ x, p x ∈ closure U := fun x => subset_closure x.property.1
  obtain ⟨⟨ν,hν,_⟩,hm⟩ := lemma_4_2_ANNS a ha hn cover D H₀ Hμ hY hne hU hy hK hs hp
    h₀ hz hb hg hμ hest
  obtain ⟨h₁,h₂,h₃,_⟩ := hm ν hν
  have hu := (psh_iff (hU.sdiff hY.isClosed)).mpr ⟨hs,hp⟩
  have hr : Regular (H n) p u := fun x => hu.at_point (hU.sdiff hY.isClosed) x.property
  refine ⟨pieces_exist (h := h) ho.continuous hK hi MeasurableSet.univ,?_⟩
  intro R
  obtain ⟨he,hf,hg⟩ := R.assemble ho a ha hn hK hi hν hr
  rw [setLIntegral_univ] at he
  rw [integrableOn_univ] at hf
  rw [integrableOn_univ,setIntegral_univ] at hg
  exact ⟨he.symm.trans h₁,hf.mp h₂,(hg h₂).symm.trans h₃⟩

end DivisorNeighborhoods.VersionSeven
