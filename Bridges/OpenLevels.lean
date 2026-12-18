module

public import Bridges.OpenVanishing
public import Bridges.SectionForm

/-!
# Applying the Kähler argument on a neighborhood

No divisor, sheaf or formal neighborhood is changed in the hypotheses.
We restrict the output of Lemma 4.1, apply Lemma 4.2 and Stokes on the
open set, and carry the resulting levels back to the original manifold.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Shrink
open Filter Set Kahler
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Assembly Ueda
variable {M : Type} [TopologicalSpace M] {Y U : Set M} {O : TopologicalSpace.Opens M}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [ChartedSpace E M] {Φ : M → ℝ}

omit [NormedSpace ℂ E] in
/-- Shrinking v7's ambient space has no effect on regularity of levels. -/
theorem regular {V : Set O} {t : ℝ} :
    RegularValue E (Φ ∘ Subtype.val) (V \ inside O Y) t ↔
      RegularValue E Φ (Subtype.val '' V \ Y) t := by
  constructor
  · rintro h x ⟨⟨⟨z,hz,rfl⟩,hn⟩,he⟩
    rw [← differential E Φ z]
    exact h z ⟨⟨hz,hn⟩,he⟩
  · intro h z hz
    rw [differential]
    exact h z.val ⟨⟨mem_image_of_mem _ hz.1.1,hz.1.2⟩,hz.2⟩

variable [FiniteDimensional ℂ E] [T2Space M]

theorem restore (hO : Y ⊆ O) {V : Set O}
    (ho : IsOpen V) (hi : inside O Y ⊆ V) (hk : IsCompact (closure V))
    (hs : closure V ⊆ inside O U)
    (hr : ∀ z ∈ V \ inside O Y, complexRank E (Φ ∘ Subtype.val) z ≤ 1)
    (hf : ∀ᶠ t : ℝ in atTop, RegularValue E (Φ ∘ Subtype.val) (V \ inside O Y) t →
      ∀ z ∈ levelSet (Φ ∘ Subtype.val) (V \ inside O Y) t,
        TangentialZero E (Φ ∘ Subtype.val) z) :
    ∃ W : Set M, IsOpen W ∧ Y ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∩ O ∧
      (∀ z ∈ W \ Y, complexRank E Φ z ≤ 1) ∧
      ∀ᶠ t : ℝ in atTop, RegularValue E Φ (W \ Y) t →
        ∀ z ∈ levelSet Φ (W \ Y) t, TangentialZero E Φ z := by
  have hc : IsCompact (Subtype.val '' closure V) := hk.image continuous_subtypeVal
  have hcl : closure (Subtype.val '' V) ⊆ Subtype.val '' closure V :=
    closure_minimal (image_mono subset_closure) hc.isClosed
  refine ⟨Subtype.val '' V,O.isOpenEmbedding'.isOpenMap _ ho,
    (image_inside hO).symm.subset.trans (image_mono hi),
    hc.of_isClosed_subset isClosed_closure hcl,hcl.trans ?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨hs hz,z.property⟩
  · rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
    rw [← rank E Φ z]
    exact hr z ⟨hz,hn⟩
  filter_upwards [hf] with s h
  rintro hreg _ ⟨⟨⟨z,hz,rfl⟩,hn⟩,he⟩
  exact (tangential E Φ z).mp (h ((regular).mpr hreg) z ⟨⟨hz,hn⟩,he⟩)

open ANNS.ChapterIII.ComplexTangent
variable {n : ℕ} [ChartedSpace (H n) M] [IsManifold 𝓘(ℂ,H n) ∞ M] [SigmaCompactSpace M]
    {J : Type} {W : J → Set M} {L : Flat.LineCocycle (E := H n) W}
    (cover : ∀ x : M, ∃ i, x ∈ W i) {m μ : ℕ} {β : ℝ}
    {R : Type} {V : R → Set M} {C : Flat.LineCocycle (E := H n) V}

/-- A single lift on the original infinitesimal neighborhood suffices.
No positivity or closedness is needed outside O. -/
theorem at_order (hO : Y ⊆ O) (Ω : Kahler.Form (H n) O)
    (D : Equations Y L) (H₀ : Reference L)
    {A : Jet.DivisorData (E := H n) Y m}
    (hA : ∀ (j : J) (y : Y) (hj : y.val ∈ W j), A.ideal y = Ideal.span {D.germ j y.val hj})
    (hn : 2 ≤ n) (hY : IsCompact Y) (hne : Y.Nonempty)
    (hU : IsOpen U) (hy : Y ⊆ U)
    (hΦ : SmoothPsh (H n) Φ (U \ Y)) (ht : Tendsto Φ (punctured Y) atTop)
    (hb : 0 < β) (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured Y,
      Φ y ≤ B * H₀.radius cover D y ^ (-β))
    (B : EqualNormRefinement L C) (hc : Y ⊆ ⋃ i, V i)
    (τ : Flat.CenterGenerator Y C) (hμ : β + 1 ≤ (μ : ℝ))
    (jet : Extension τ (Ideals.orderFor m μ)) :
    ∃ W : Set M, IsOpen W ∧ Y ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∩ O ∧
      (∀ z ∈ W \ Y, complexRank (H n) Φ z ≤ 1) ∧
      ∀ᶠ t : ℝ in atTop, RegularValue (H n) Φ (W \ Y) t →
        ∀ z ∈ levelSet Φ (W \ Y) t, TangentialZero (H n) Φ z := by
  have : SigmaCompactSpace O := VersionSeven.domain_sigma (H n) O.isOpen
  have hpos : 0 < μ := by exact_mod_cast (show 0 < (μ : ℝ) by linarith)
  obtain ⟨Hμ,hb'⟩ := metric cover hO Ω.toBackground D H₀ hY hA B hc τ hpos jet
  have hΦ' := psh (H n) O hΦ
  have ht' : Tendsto (Φ ∘ Subtype.val) (punctured (inside O Y)) atTop := by
    rwa [← tendsto_map'_iff,map_punctured hO]
  obtain ⟨b,bb,hbnd⟩ := hg
  rw [← map_punctured hO,eventually_map] at hbnd
  have hr := radius O cover D H₀
  rw [← weight O cover D Hμ,← hr] at hb'
  have hg' : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in punctured (inside O Y),
      (Φ ∘ Subtype.val) y ≤ B * (reference O H₀).radius (covers O cover) (equations O D) y ^ (-β) :=
    ⟨b,bb,by rw [hr]; exact hbnd⟩
  obtain ⟨V',ho,hi,hk,hs,hr',hf⟩ := near_of_bounds (covers O cover) Ω (equations O D)
    (reference O H₀) (reference O Hμ) hn (compact hO hY) (nonempty hO hne)
    (hU.preimage continuous_subtypeVal) (preimage_mono hy) hΦ' ht' hb hg' hμ hb'.bounds
  exact restore hO ho hi hk hs hr' hf

end DivisorNeighborhoods.Shrink
